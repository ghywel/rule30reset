// Independent direct check. At depth 10 any joint word is determined
// by the 21 sites -10..10 of the start row, with no exterior needed.
#include <cassert>
#include <initializer_list>
#include <cstdio>
#include <cstdint>
unsigned mask[1<<21];
int main(int argc,char** argv){
    if(argc!=2)return 2;
    int possible=0;
    for(uint32_t launch=0;launch<(1<<21);launch++){
        uint32_t x=launch,j=0;
        for(int i=0;i<10;i++){
            j=4*j+((x>>9)&3); // current C, W
            x=(x<<1)^(x|(x>>1));
        }
        j=2*j+((x>>10)&1);
        if(!mask[j])++possible;
        mask[j]=4;
    }
    assert(possible==19308);
    FILE *f=fopen(argv[1],"rb");assert(f);
    uint32_t j=0,pending=0;
    for(int i=0;i<9721137;i++){
        char s[4];if(fread(s,1,4,f)!=4)return 1;
        int c=s[0]-48,w=s[1]-48;
        if(i>=11){assert(mask[pending]&4);mask[pending]|=1<<c;}
        pending=(2*j+c)&((1<<21)-1);
        j=(4*j+2*c+w)&((1<<20)-1);
    }
    int failed=0;
    for(int i=0;i<(1<<21);i++)if(mask[i]&&mask[i]!=7){
        ++failed;
        assert((i==3&&mask[i]==5)||(i==2&&mask[i]==6));
    }
    assert(failed==2);
    for(auto t:{4297376,9721124,2415750,4126072}){
        char s[52];if(fseek(f,4*t,SEEK_SET)||fread(s,1,52,f)!=52)return 1;
        int a=t==4297376||t==9721124;
        uint32_t id=0;
        for(int i=0;i<11;i++)id=4*id+2*(s[4*i]-48)+(s[4*i+1]-48);
        assert((id>>1)==(a?3:2) && (id&1)==unsigned(a));
        assert(s[44]-48==1-a);
        assert(s[48]-48==(t==4297376||t==4126072));
    }
    fclose(f);
    printf("Direct row enumeration passed, %d feasible, %d direct, %d one step later.\n",possible,possible-failed,failed);
}
