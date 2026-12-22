"""Two further exclusions for costly phase-zero arrivals surviving budget 2600."""
from pathlib import Path
import subprocess as sp,sys,tempfile
M='1001001000000000101000000000'
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    t=Path(sys.argv[1]).read_text().split('int main()')[0]
    t+='int main(){graph();'
    for slips in [[0,3,16,18,34],[0,3,34,44,46]]:
        h=slips[-1]+1
        s='0'*128
        for i in range(h):
            s+=str(int(s[-28]) ^ int(i in slips))
        s+=(M*7)[h:h+100]
        assert len(s)==228+h
        assert [i-100 for i in range(len(s)-28) if s[i]!=s[i+28]]==slips
        assert s[-128:]==(M*7)[h:h+128]
        t+='check(empty_layer("'+s+'",8000));'
    (p/'main.cpp').write_text(t+'}')
    sp.run(['clang++','-std=c++17','-O3',str(p/'main.cpp'),'-o',str(p/'filter')],check=True)
    sp.run([str(p/'filter')],check=True)
    print('White to phase 0, slips 0 3 16 18 34 and 0 3 34 44 46, empty layers at budget 8000.')
