// Cross-check every spatial preimage of the remaining eleven-step words.
// Input frontier.txt. Output rows west-to-east, including the forced gap.
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
using namespace std;
struct Record {
    string word;
    int last=0, count=0, want=0;
    bool print=false;
};
static Record table[2*177147];
int main(int argc,char** argv){
    if(argc!=2)return 2;
    ifstream f(argv[1]);
    string line;
    int markers=0;
    while(getline(f,line)){
        if(line.size()<11 || line.find_first_not_of("012")!=11)continue;
        istringstream in(line);
        string word,kind;int last,count,visits;
        in>>word>>last>>count>>visits>>kind;
        int key=0;
        for(char s:word)key=key*3+s-'0';
        auto& rec=table[2*key+last];
        assert(rec.word.empty());
        rec.word=word;rec.last=last;rec.want=count;rec.print=kind=="escape";
        markers+=rec.print;
    }
    int remain=0,distinct=0;
    for(uint32_t row=0;row<(1u<<23);++row){
        uint32_t x=row;
        int id=0;
        for(int i=0;i<11;++i){
            id=3*id+((x>>11&1)?2:(x>>12&1));
            x=(x<<1)^(x|(x>>1));
        }
        auto& rec=table[2*id+int(x>>11&1)];
        if(!rec.count++)++distinct;
        if(!rec.print)continue;
        ++remain;
        size_t offset=rec.word.find("0000");
        assert(offset<=7);
        x=row;
        for(size_t i=0;i<offset;i++)x=(x<<1)^(x|(x>>1));
        assert(((x>>8)&255)==0);
        cout<<rec.word<<' '<<rec.last<<' ';
        for(int j=0;j<23;++j)cout<<(row>>j&1);
        cout<<" gap_tick +"<<offset<<'\n';
    }
    for(const auto& rec:table)if(!rec.word.empty())assert(rec.count==rec.want);
    assert(distinct==44922 && markers==15 && remain==29);
    cout<<markers<<" markers, "<<remain<<" rows out of "<<(1u<<23)<<'\n';
}
