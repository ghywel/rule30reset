"""Check all three four-row interventions by explicit Rule 30 evolution.
Run with Python 3.10 or newer. No optimisation solver or large input needed.
"""
from pathlib import Path
from motif import counts, score, threshold
from six import runs

if not __debug__: raise SystemExit('enable assertions')
N,C,h=16777216,12695131,786
prior=[10426584,10429359,10429921,10428864,10430468]
W=2*(N-4)+1-C
D=-3274722294
west=-253248
# Complete suffixes in western-to-eastern order. One block of the
# middle intervention adds a four-bit period not needed by the two others.
words=['00001','00101','01011','01111','1110100000','00111','0001','01']
cases={
    -2:[5983,1161500,236535,699289,805897,456265,0,1232],
     0:[377835,1326041,568788,947686,474387,556,2329,789],
     2:[3334,1160326,234181,697525,808254,459504,0,1202]
}

def back(bits):
    # Last two bits of the previous fixed prefix from 31 forward updates.
    # Then invert the known bits from east to west as in R372.
    v=int(bits,2)
    for _ in range(31):v=(v>>2)^((v>>1)|v)
    a=[v&1,(v>>1)&1]
    for b in reversed(bits):a.append(int(b)^(a[-1]|a[-2]))
    s=''.join(map(str,reversed(a)))
    v=int(s,2)
    assert ((v>>2)^((v>>1)|v))%(1<<len(bits))==int(bits,2)
    return s

def main():
    bits=(Path(__file__).resolve().parents[1]/'tally'/'context.bits').read_text().strip()
    for _ in range(4): bits=back(bits)
    assert len(bits)==2*(h+3)
    for target,multiplicities in cases.items():
        row=''.join(word*k for word,k in zip(words,multiplicities))
        assert len(row)==W and row.endswith('1')
        # Recover the predecessor of the whole substituted suffix.
        right=mid=earlier=0
        for ch in reversed(row[2:]):
            left=int(ch)^(mid|right)
            earlier+=left
            right,mid=mid,left
        assert earlier!=prior[0]
        x=int(bits+row,2)
        mask=(1<<W)-1
        total=0
        b=[]
        for j in range(h+4):
            black=(x&mask).bit_count()
            if j<4:b.append(black)
            else:total+=2*black-W-2*j
            if j==3:
                # Reverse orientation for motif.counts, bit zero is west there.
                assert (x>>(W+6))&3==0
                u=int(format(x&mask,'0%db'%(W+6))[::-1],2)
                g=runs(u,W+6)
                assert g>=2761398
                value=score(counts(u,W+6))[0]
                assert 2*(value-threshold())>=target
            if j<h+3:
                x=x^((x<<1)|(x<<2))
                mask=(mask<<2)|3
        assert b==prior[1:] and D+west+total==target
        print('final',target,'matched',*b,'required earlier',earlier,'actual',prior[0],
              '001',g,'C',value,'future suffix',total,flush=True)

if __name__=='__main__':main()
