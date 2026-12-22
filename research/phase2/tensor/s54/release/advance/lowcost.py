"""S54. Exhaust all five-slip type changes and all six-slip nonwhite returns.

Run python3 -I lowcost.py .../schedule/schedule.cpp [six|five|all]
Only finite, necessary conditions are used. Survivors are not claimed attainable.
"""
from collections import Counter
from pathlib import Path
import subprocess as sp
import tempfile, sys

schedule=Path(sys.argv[1]).read_text().split("int main()")[0]
mode=sys.argv[2] if len(sys.argv)>2 else 'all'
assert mode in ['six','five','all']
tmp=tempfile.TemporaryDirectory()
src=Path(tmp.name)/'filter.cpp'
exe=Path(tmp.name)/'filter'
src.write_text(schedule+r"""
int main() {
    graph();
    visit(component,"");
    check(language.size()==3253);
    for (const auto& s:language) cout<<s<<'\n';
    cout.flush();
    int budget; string w;
    while(cin>>budget>>w) cout<<int(empty_layer(w,budget))<<endl;
}
""")
sp.run(['clang++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
proc=sp.Popen([str(exe)],text=True,stdin=sp.PIPE,stdout=sp.PIPE)
L={proc.stdout.readline().strip() for _ in range(3253)}
assert len(L)==3253 and all(len(w)==28 for w in L)
def exclude(w,budget):
    print(budget,w,file=proc.stdin,flush=True)
    ans=proc.stdout.readline().strip()
    assert ans in ('0','1')
    return ans=='1'
M='1001001000000000101000000000'; W='0'*28
def rot(w,i): return (w*2)[i%28:i%28+28]
cal=[rot(M,i) for i in range(28)]+[W]
def diff(p,q): return sum(a!=b for a,b in zip(p,q))
def readable(w): return all(w[i:i+28] in L for i in range(len(w)-27))

# Work on the calendar of the first slip i. P is known at [i-100,i+27].
# Index 0 below is the first *changed* output, b(i+28).
# With total cost six and unequal nonwhite endpoints, each of the six
# mismatches flips exactly once. The identical-endpoint case must have
# three flips in the first 28 comparisons by Tests.departure + roundTrip.
# For a change of type at cost five, every mismatch flips exactly once.
# Therefore after 28 comparisons only mismatches with Q can flip, once each.
initial={}
for a,p in enumerate(cal):
    for r in sorted(L):
        if r[0]==p[0] or not readable(p+r): continue
        k=diff(p,r)
        for b,q in enumerate(cal):
            if p==q==W: continue
            if W in (p,q):
                if mode=='six': continue
                cost=5
            else:
                if mode=='five': continue
                cost=6
                if p==q and k!=3: continue
                if k<=2: continue   # Tests.departure for nonwhite p
            if k+diff(r,q)==cost:
                initial.setdefault((a,r),[]).append(b)
print('first blocks',len(initial),flush=True)
for budget in [600,2400]:
    initial={key:v for key,v in initial.items() if not exclude(cal[key[0]]*4+key[1],budget)}
    print('after departure check',budget,len(initial),flush=True)

def grow(a,b,r):
    p,q=cal[a],cal[b]
    def rec(t,slips):
        # t is all generated outputs starting at the first changed one.
        n=len(t)
        if t[-28:]==rot(q,n):
            # The new template actually starts at b(i+h), where h=j+1-i.
            h=slips[-1]+1
            left=rot(p,12)*4+rot(p,12)[:16]
            assert len(left)==128 and left[-28:]==p
            right=rot(q,h)*4+rot(q,h)[:16]
            z=(left+t)[:100+h]+right
            assert z[:128]==left and z[128:128+n]==t
            assert [s for s in range(h+200) if z[s]!=z[s+28]]==[100+s for s in slips]
            if readable(z): yield (a,b,tuple(slips)),z
            return
        # No gap between successive slips exceeds 100. Otherwise split
        # here; both shorter brackets cost >=4 by groupCost.
        while n<=slips[-1]+100:
            bit=q[n%28]
            if bit!=t[-28] and t[-27:]+bit in L:
                yield from rec(t+bit,slips+[n])
            if t[-27:]+t[-28] not in L: return
            t+=t[-28]; n+=1
    yield from rec(r,[k for k in range(28) if r[k]!=p[k]])
words={key:z for (a,r),ends in initial.items() for b in ends for key,z in grow(a,b,r)}
print('full records',len(words),flush=True)
# The last 28-bit block before the new template begins is shared by
# many records. Test it together with four whole periods of the new type.
for budget in [600,2400]:
    banned={w for w in sorted({z[-156:-16] for z in words.values()}) if exclude(w,budget)}
    words={k:w for k,w in words.items() if w[-156:-16] not in banned}
    print('after arrival check',budget,len(words),flush=True)
for budget in [600,2600]:
    words={k:w for k,w in words.items() if not exclude(w,budget)}
    print('after full check',budget,len(words),flush=True)
for (a,b,S),z in sorted(words.items()):
    print('left',a,'right',b,'slips',*S)
proc.stdin.close()
assert proc.wait()==0
