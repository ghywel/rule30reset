"""picture.py FILE: three growths from the same 15 cells beside the same black wall (right edge), 252 ticks each.
Left: every added cell black, the pyramid beside a wall. Middle: added cell opposite to the last cell, the West ring.
Right: black, white, white, repeated. The bar beside each wall repeats the colour of the last cell."""
import sys,zlib,struct
T=252; Z=3; start=[int(c) for c in '010111011101100']
laws=[lambda t,x:1, lambda t,x:1-x[-1], lambda t,x:int(t%3==0)]
INK,PAPER,OUT,WALL,A,B=(24,24,28),(252,252,250),(226,228,233),(196,62,48),(24,24,28),(247,206,96)
def grow(x,v):
    r=[1]+x+[1]
    return [v]+[r[i-1]^(r[i]|r[i+1]) for i in range(1,len(x)+1)]
rows=[]; xs=[start[:] for _ in laws]; W=len(start)+T
for t in range(T):
    line=[]
    for k,law in enumerate(laws):
        x=xs[k]
        cells=[OUT]*(W-len(x))+[INK if c else PAPER for c in x]+[WALL]
        line+=[c for c in cells for _ in range(Z)]+[OUT]*Z+[A if x[-1] else B]*(5*Z)+[(255,255,255)]*(6*Z if k<2 else 0)
        xs[k]=grow(x,law(t,x))
    rows+=[line]*Z
h,w=len(rows),len(rows[0])
raw=b''.join(b'\0'+b''.join(bytes(c) for c in r) for r in rows)
def chunk(k,d): return struct.pack('>I',len(d))+k+d+struct.pack('>I',zlib.crc32(k+d))
open(sys.argv[1],'wb').write(b'\x89PNG\r\n\x1a\n'+chunk(b'IHDR',struct.pack('>IIBBBBB',w,h,8,2,0,0,0))+chunk(b'IDAT',zlib.compress(raw,9))+chunk(b'IEND',b''))
print(w,'x',h)
