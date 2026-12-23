// clang++ -std=c++17 -O3 -fobjc-arc -framework Foundation -framework Metal metal.mm -o metal
// Exact Rule 30 population, blocks of 256 time steps. Bit zero is west.
// 32 hardware lanes, each containing 512 bits. The lowest lane is a 512-bit
// halo. Artificial boundary bits cannot reach the 31 output lanes in 256 ticks.
#ifdef NDEBUG
#error Assertions required
#endif
#import <Metal/Metal.h>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cassert>
#include <cstring>
#include <string>


using U=uint32_t;
using L=uint64_t;
// Halo and tile sizes are in units of uint4, or 128 cells.
constexpr U Steps=256, Halo=4, Tile=124, Shards=64, Batch=16;
static_assert(Tile*128 <= UINT16_MAX && Halo*128 == 2*Steps);
static const char* src=R"metal(
#include <metal_stdlib>
using namespace metal;
struct Config {uint first,groups,slice,capture;};
inline uint tick(uint x,uint prev){
    return ((x<<2)|(prev>>30))^((x<<1)|(prev>>31)|x);
}
kernel void advance(device const uint4 *a [[buffer(0)]],
                    device uint4 *b [[buffer(1)]],
                    device ushort *p [[buffer(2)]],
                    device uint4 *prior [[buffer(3)]],
                    constant Config &c [[buffer(4)]],
                    uint gid [[threadgroup_position_in_grid]],
                    uint lane [[thread_index_in_simdgroup]]){
    uint tile=gid+c.first;
    uint pos=tile*124+lane*4;
    uint4 v0=a[pos+0];
    uint4 v1=a[pos+1];
    uint4 v2=a[pos+2];
    uint4 v3=a[pos+3];
    uint recorded=0;
    #pragma clang loop unroll_count(8)
    for(uint s=0;s<256;s++){
        uint4 q=popcount(v0)+popcount(v1)+popcount(v2)+popcount(v3);
        uint n=simd_sum(lane<1?0u:q.x+q.y+q.z+q.w);
        // Rotate the lane holding each total, then store 32 values together.
        if(lane==(s&31))recorded=n;
        if((s&31)==31)p[tile*256+s-31+lane]=ushort(recorded);
        if(s==255 && lane>=1 && c.capture){prior[pos+0]=v0;prior[pos+1]=v1;prior[pos+2]=v2;prior[pos+3]=v3;}
        // Wrap only into the discarded halo. No halo outputs are counted.
        uint l=simd_shuffle(v3.w,ushort((lane+31)&31));
        v3=uint4(tick(v3.x,v2.w),tick(v3.y,v3.x),tick(v3.z,v3.y),tick(v3.w,v3.z));
        v2=uint4(tick(v2.x,v1.w),tick(v2.y,v2.x),tick(v2.z,v2.y),tick(v2.w,v2.z));
        v1=uint4(tick(v1.x,v0.w),tick(v1.y,v1.x),tick(v1.z,v1.y),tick(v1.w,v1.z));
        v0=uint4(tick(v0.x,l),tick(v0.y,v0.x),tick(v0.z,v0.y),tick(v0.w,v0.z));
    }
    if(lane>=1){b[pos+0]=v0;b[pos+1]=v1;b[pos+2]=v2;b[pos+3]=v3;}
}
kernel void reduce_pop(device const ushort *p [[buffer(0)]],
                       device uint *sums [[buffer(1)]],
                       constant Config &c [[buffer(2)]],
                       uint shard [[threadgroup_position_in_grid]],
                       uint s [[thread_index_in_threadgroup]]){
    uint n=0;
    for(uint k=shard;k<c.groups;k+=64)n+=uint(p[k*256+s]);
    sums[(c.slice*64+shard)*256+s]=n;
}
)metal";
struct Config{U first,groups,slice,capture;};
static void fail(NSError *err){
    fprintf(stderr,"Metal: %s\n",err ? err.localizedDescription.UTF8String : "device or allocation unavailable");
    exit(2);
}
static L number(const char *s){
    size_t k=0;
    auto n=std::stoull(s,&k);
    assert(k && !s[k] && s[0]!='-');
    return n;
}
static size_t bytes(L t){return (t/32+1)*8;}
static void check(const void *bits,L t,size_t capacity){
    const auto* row=(const L*)bits;
    assert((row[0]&1) && (row[t/32]>>((t%32)*2))==1);
    for(size_t i=t/32+1;i<capacity/8;++i)assert(!row[i]);
}
static void save(const char* path,const void *bits,L t,size_t capacity){
    check(bits,t,capacity);
    FILE* f=fopen(path,"wb");
    if(!f||fwrite(bits,1,bytes(t),f)!=bytes(t)||fclose(f))abort();
}
int main(int argc,char**argv){
    if(argc!=7 && argc!=8)return 2;
    const L start=number(argv[1]),end=number(argv[2]),P=number(argv[3]);
    assert(start<end && start%Steps==0 && end%Steps==0 && P>=1 && P<=10);
    // 64 shards of 32-bit population totals. Every lane, including the halo,
    // has a 32-bit index. Guard against overflowing any GPU intermediate.
    if(end>(L(1)<<35))return 2; // defer to the full-width CPU scanner
    const U groups=U(2*end/(Tile*128)+1);
    assert((L(groups)+Shards-1)/Shards*Tile*128<=UINT32_MAX);
    assert(L(groups)*Steps<=UINT32_MAX);
    const size_t cap=size_t(groups)*Tile*16;
    const size_t off=Halo*16;
    const bool capture=(argc==8);
    @autoreleasepool{
        id<MTLDevice> device=MTLCreateSystemDefaultDevice();
        if(!device)fail(nil);
        NSError *err=nil;
        id<MTLLibrary> lib=[device newLibraryWithSource:[NSString stringWithUTF8String:src] options:nil error:&err];
        if(!lib)fail(err);
        auto pipeline=[&](NSString *name){
            NSError *e=nil;
            auto state=[device newComputePipelineStateWithFunction:[lib newFunctionWithName:name] error:&e];
            if(!state)fail(e);
            return state;
        };
        auto advance=pipeline(@"advance");
        auto reduce=pipeline(@"reduce_pop");
        if(advance.threadExecutionWidth!=32 || reduce.maxTotalThreadsPerThreadgroup<256)return 2;
        auto alloc=[&](size_t size){
            auto b=[device newBufferWithLength:size options:MTLResourceStorageModeShared];
            if(!b)fail(nil);
            return b;
        };
        auto a=alloc(cap+off),b=alloc(cap+off);
        auto prior=alloc(capture ? cap+off : 16);
        auto counts=alloc(size_t(groups)*Steps*2);
        auto sums=alloc(size_t(Batch)*Steps*Shards*4);
        auto queue=[device newCommandQueue];
        if(!queue)fail(nil);
        auto bits=[&](id<MTLBuffer> buf){return (unsigned char*)buf.contents+off;};
        memset(a.contents,0,cap+off);memset(b.contents,0,cap+off);
        if(!start)bits(a)[0]=1;
        else{
            FILE *f=fopen(argv[4],"rb");
            if(!f||fread(bits(a),1,bytes(start),f)!=bytes(start)||fgetc(f)!=EOF||ferror(f)||fclose(f))return 3;
        }
        check(bits(a),start,cap);
        // Independently check the first count of every new GPU batch on the CPU.
        L expected=0;
        const auto* input=static_cast<const L*>(a.contents)+off/8;
        for(size_t i=0;i<bytes(start)/8;++i)expected+=__builtin_popcountll(input[i]);
        FILE *out=fopen(argv[6],"wb");
        if(!out)return 4;
        U first=0;
        for(L t=start;t<end;){
            @autoreleasepool{
                auto command=[queue commandBuffer];
                auto enc=[command computeCommandEncoder];
                if(!enc)fail(nil);
                // Shorter command buffers at deep rows to limit GPU wait times.
                U limit=std::min<U>(Batch,1+1048576/groups);
                U slices=t==start ? 1 : U(std::min<L>(limit,(end-t)/Steps));
                for(U j=0;j<slices;++j){
                    const Config c{first,groups,j,U(capture && t+(j+1)*Steps==end)};
                    [enc setComputePipelineState:advance];
                    [enc setBuffer:a offset:0 atIndex:0];
                    [enc setBuffer:b offset:0 atIndex:1];
                    [enc setBuffer:counts offset:0 atIndex:2];
                    [enc setBuffer:prior offset:0 atIndex:3];
                    [enc setBytes:&c length:sizeof(c) atIndex:4];
                    [enc dispatchThreadgroups:MTLSizeMake(groups-first,1,1) threadsPerThreadgroup:MTLSizeMake(32,1,1)];
                    [enc setComputePipelineState:reduce];
                    [enc setBuffer:counts offset:0 atIndex:0];
                    [enc setBuffer:sums offset:0 atIndex:1];
                    [enc setBytes:&c length:sizeof(c) atIndex:2];
                    [enc dispatchThreadgroups:MTLSizeMake(Shards,1,1) threadsPerThreadgroup:MTLSizeMake(Steps,1,1)];
                    std::swap(a,b);
                }
                [enc endEncoding];[command commit];[command waitUntilCompleted];
                if(command.status!=MTLCommandBufferStatusCompleted)fail(command.error);
                if(t==start && !capture){
                    // A matching prefix at t and t+256 repeats from t forever.
                    // Leave both copies and the matching groups' population buffers in place.
                    while(first<groups && !memcmp(bits(a)+size_t(first)*Tile*16,
                          bits(b)+size_t(first)*Tile*16,Tile*16))++first;
                    assert(first<groups);
                }
                auto sum=(const U*)sums.contents;
                for(U j=0;j<slices;++j){
                    L pop[Steps]={};
                    for(U h=0;h<Shards;++h)
                        for(U s=0;s<Steps;++s)pop[s]+=sum[(j*Shards+h)*Steps+s];
                    for(U s=0;s<Steps;++s)assert(pop[s]>0 && pop[s]<=2*(t+s)+1);
                    if(t==start)assert(pop[0]==expected);
                    if(fwrite(pop,8,Steps,out)!=Steps)abort();
                    t+=Steps;
                }
            }
        }
        if(fclose(out))return 5;
        save(argv[5],bits(a),end,cap);
        if(capture)save(argv[7],bits(prior),end-1,cap);
    }
}
