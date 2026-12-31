"""picture.py DIR: two pictures, written into the directory DIR.

growths.png: three growths from the same 15 cells beside the same black wall, 252 ticks each. Left: every added cell black,
the pyramid beside a wall. Middle: added cell opposite to the last cell, the West ring. Right: black, white, white, repeated.
crystals.png: the four repeating patterns of period 36, 108 ticks each, from the shortest starts that repeat at once
(replay.txt, item 9). The first three stand beside a black wall (red line), the last beside a white one (blue line).
The bar beside each wall repeats the colour of the last cell."""
import sys,zlib,struct
INK,PAPER,OUT,RED,BLUE,YELLOW,GAP=(24,24,28),(252,252,250),(226,228,233),(196,62,48),(52,110,190),(247,206,96),(255,255,255)
def grow(x,v,wall):
    r=[1]+x+[wall]
    return [v]+[r[i-1]^(r[i]|r[i+1]) for i in range(1,len(x)+1)]
def draw(name,panels,T,Z):
    rows=[]; xs=[[int(c) for c in s] for s,_,_ in panels]
    for t in range(T):
        line=[]
        for k,(s,law,wall) in enumerate(panels):
            x=xs[k]; cells=[OUT]*(len(s)+T-len(x))+[INK if c else PAPER for c in x]+[RED if wall else BLUE]
            line+=[c for c in cells for _ in range(Z)]+[OUT]*Z+[INK if x[-1] else YELLOW]*(5*Z)+[GAP]*(6*Z if k+1<len(panels) else 0)
            xs[k]=grow(x,law(t,x),wall)
        rows+=[line]*Z
    raw=b''.join(b'\0'+b''.join(bytes(c) for c in r) for r in rows)
    def chunk(k,d): return struct.pack('>I',len(d))+k+d+struct.pack('>I',zlib.crc32(k+d))
    open(sys.argv[1]+'/'+name,'wb').write(b'\x89PNG\r\n\x1a\n'+chunk(b'IHDR',struct.pack('>IIBBBBB',len(rows[0]),len(rows),8,2,0,0,0))+chunk(b'IDAT',zlib.compress(raw,9))+chunk(b'IEND',b''))
start='010111011101100'
draw('growths.png',[(start,lambda t,x:1,1),(start,lambda t,x:1-x[-1],1),(start,lambda t,x:int(t%3==0),1)],252,3)
second=lambda t,x:int(t%3==1)
draw('crystals.png',[('10111110',second,1),('1011000100000111',second,1),('1011000100000111010',second,1),('10110001000001111',second,0)],108,4)
