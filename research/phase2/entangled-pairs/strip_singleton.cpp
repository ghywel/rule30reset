// The I433 model, candidate elimination and scoring functions are unchanged.
#define main i433_frozen_experiment
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#include "strip_decoder.cpp"
#pragma GCC diagnostic pop
#undef main

constexpr std::array<int,2> launch{16384,131072};

// Return the bits at physical sites -16,...,0, LSB west, on every tick.
Row singleton(int finalAge) {
    const int pad=(finalAge/64+3)*64, centre=pad/64;
    std::vector<u64> r(2*centre+1),next(r.size());
    r[centre]=1;
    Row result(finalAge+1);
    for(int t=0;t<=finalAge;++t) {
        result[t]=(r[centre-1]>>48)|((r[centre]&1)<<16);
        if(t==finalAge)break;
        const int first=(pad-t-1)/64,last=(pad+t+1)/64;
        for(int j=first;j<=last;++j) {
            u64 left=(r[j]<<1)|(r[j-1]>>63);
            u64 right=(r[j]>>1)|(r[j+1]<<63);
            next[j]=left^(r[j]|right);
        }
        r.swap(next);
    }
    return result;
}

int main() {
    Model model;
    Row full=singleton(launch.back()+BURN+N);
    for(int a:launch) {
        u64 checksum=0xcbf29ce484222325ULL;
        for(int t=a;t<=a+BURN+N;++t)
            checksum=(checksum^full[t])*0x100000001b3ULL;
        std::cerr<<"epoch "<<a<<" 17-site sequence checksum "<<std::hex<<checksum<<std::dec<<"\n";
        for(int d:gaps) {
            Row clip(BURN+N+1);
            for(int t=0;t<=BURN+N;++t)clip[t]=full[a+t]>>(16-d);
            // All candidate states and both feature histories reset per (a,d).
            test(model,clip,clip,a,d,false);
        }
    }
}
