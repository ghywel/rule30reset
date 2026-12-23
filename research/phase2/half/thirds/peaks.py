"""Verify complete model peaks and split their margins into count and position."""
import sys,subprocess
from pathlib import Path
from fractions import Fraction

early=Path(sys.argv[1]).read_bytes()
assert len(early)==8*87868
M=I=0
for j in range(0,len(early),8):
    c=int.from_bytes(early[j:j+8],'little')
    M+=2*c.bit_count()-64
    I+=M
a,b=(int.from_bytes(early[-16:-8],'little'),c)
states={87868:[87868,a,b,M,I]}
for line in Path(sys.argv[2]).read_text().splitlines():
    cols=line.split()
    if cols[0]=='resume':states[int(cols[1])]=cols[1:]
for w,expect in [(497613141,-38471510923440),(1329772468,9368246548568),
                 (113617093183,-40755130396928308),
                 (269038418696,73107915998346548)]:
    k=max(r for r in states if r<w)
    prev,end=subprocess.check_output([sys.argv[3],*map(str,states[k]),str(w+1)],text=True).splitlines()
    v,a,b,after,last=(int(x,0) for x in end.split())
    i=int(prev.split()[1])
    assert v==w+1 and last-i==after and i==expect
    m=after-2*b.bit_count()+64
    s=1 if i>0 else -1
    assert 0<s*m<=64 and s*after<=0
    print('w',w,'64I',i,'64M',m,'next',after)
    print('black share - 1/2',float(Fraction(m,128*w)))
    print('mean index white minus black',float(Fraction(64*w*(2*i-(w+1)*m),(64*w)**2-m*m)))
    print('black minus white, reversed order',float(Fraction(((w+1)*m-i)*1000,64*757)))
