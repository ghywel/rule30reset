// cover FILE.col [limit] prints forced predictor exclusions by joint length.
// Every recorded witness uses the next C directly, without relying on
// recurrence of any finite segment. Compile with assertions enabled.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
constexpr int depth = 13, none = 1000000000;
struct Cell {
    int first[2]={none,none}; // prefixes consumed through the next C
    int rejected=none;
    unsigned char east=0;    // mask of current Y under any eastern launch
};
vector<Cell> a[depth+1];
void allLaunches(){
    // At level k keep a base-3 word and an eastern remainder of depth+1-k
    // bits, nearest bit first (LSB). Only those bits can affect the k..depth
    // Y readings. A black centre always masks Y to 1.
    uint64_t radix=1;
    vector<uint64_t> states(1<<(depth+1));
    for(size_t i=0;i<states.size();++i)states[i]=i;
    for(int k=0;k<=depth;k++){
        a[k].resize(2*radix);
        int width=depth+1-k, mask=(1<<width)-1;
        vector<uint64_t> next;
        for(uint64_t v:states){
            int word=v>>width,x=v&mask;
            for(int c=0;c<2;c++){
                a[k][2*word+c].east |= 1<<(c|(x&1));
                if(k<depth){
                    uint64_t w=3*word+(c?2:(x&1));
                    int e=(((x<<1)|c)^(x|(x>>1)))&(mask>>1);
                    next.push_back((w<<(width-1))|e);
                }
            }
        }
        sort(next.begin(),next.end());
        next.erase(unique(next.begin(),next.end()),next.end());
        states.swap(next);
        radix*=3;
    }
}
int main(int argc,char**argv){
    if(argc<2 || argc>3)return 2;
    allLaunches();
    FILE *f=fopen(argv[1],"rb");assert(f);
    int n=argc==3?atoi(argv[2]):none, word[depth+1]={};
    char s[4];
    int b=0,expected=1,previous=0;
    while(b<n && fread(s,1,4,f)==4){
        int c=s[0]-'0',w=s[1]-'0',e=s[2]-'0';
        assert(c==expected && (w==0||w==1) && (e==0||e==1) && s[3]=='\n');
        // On entry at date b, word[k] encodes the k ticks preceding b-1.
        // Store C(b) as evidence for the markers ending at b-1.
        if(b){
            for(int k=min(b-1,depth);k>=0;k--){
                Cell &r=a[k][2*word[k]+(previous==2)];
                if(r.first[c]==none)r.first[c]=b+1;
                if(k<depth) word[k+1]=3*word[k]+previous;
            }
        }
        expected=w^(c|e);
        previous=c?2:e;
        ++b;
    }
    fclose(f);
    printf("ticks %d\n",b);
    printf("k feasible seen direct rejected seen_cutoff direct_cutoff rejection_cutoff\n");
    for(int k=depth;k>=0;k--){
        int feasible=0, seen=0, direct=0, rejected=0, best=0, raw=0, allseen=0;
        for(int id=0;id<int(a[k].size());++id){
            Cell &z=a[k][id];
            if(!z.east){assert(z.first[0]==none&&z.first[1]==none);continue;}
            ++feasible;
            int date=min(z.first[0],z.first[1]);
            allseen=max(allseen,date<none?date-1:none);
            seen+=min(z.first[0],z.first[1])<none;
            int d=max(z.first[0],z.first[1]);direct+=d<none;raw=max(raw,d);
            z.rejected=0;
            for(int c=0;c<=1;c++){
                int all=0;
                for(int y=0;y<=1;y++)if(z.east>>y&1){
                    int child=(3*(id>>1)+((id&1)?2:y))*2+c;
                    assert(k==depth || a[k+1][child].east);
                    all=max(all,k==depth?none:a[k+1][child].rejected);
                }
                z.rejected=max(z.rejected,min(z.first[1-c],all));
            }
            if(k==10 && d==none && b>=(1<<23)){
                int x=id>>1;
                char hist[11]={};
                for(int j=9;j>=0;j--){hist[j]='0'+x%3;x/=3;}
                printf("  depth-10 missing fork %s %d c0 %d c1 %d rejected %d\n",
                    hist,id&1,z.first[0]<none?z.first[0]:-1,z.first[1]<none?z.first[1]:-1,z.rejected<none?z.rejected:-1);
            }
            if(k==11 && z.rejected==none && b==12582912) {
                int x=id>>1; char hist[12]={};
                for(int j=10;j>=0;j--){hist[j]='0'+x%3;x/=3;}
                printf("  depth-11 candidate %s %d c0 %d c1 %d mask %d\n",hist,id&1,
                    z.first[0]==none?-1:z.first[0]-k-2,z.first[1]==none?-1:z.first[1]-k-2,z.east);
            }
            rejected+=z.rejected<none;
            best=max(best,z.rejected);
        }
        printf("%d %d %d %d %d %d %d %d\n",k,feasible,seen,direct,rejected,allseen==none?-1:allseen,raw==none?-1:raw,best==none?-1:best);
    }
}
