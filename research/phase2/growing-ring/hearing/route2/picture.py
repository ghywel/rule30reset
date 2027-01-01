"""Draw three finite histories on one spatial scale. Run replay.py --draw."""
from html import escape


def draw(path, examples, tile):
    w, h = 1100, 838
    ink, sub, paper = '#172f3e', '#405c6f', '#f7f8f6'
    warm, honey = '#cc4122', '#f4d7ba'
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" font-family="Helvetica,Arial,sans-serif">',
           '<title>Two ways a repeating pattern can take over a Rule 30 row</title>',
           '<desc>The first mismatching cell advances six places every tick or alternates three and nine, in either order.</desc>']

    def box(x,y,a,b,color,r=0):
        out.append(f'<rect x="{x}" y="{y}" width="{a}" height="{b}" rx="{r}" fill="{color}"/>')

    def text(x,y,s,size=15,col=ink,weight=400,anchor='start'):
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" fill="{col}" text-anchor="{anchor}">{escape(str(s))}</text>')

    box(0,0,w,h,paper)
    text(36,43,'How the 14-tick pattern takes over a row',30,ink,700)
    text(37,73,'Read down from tick 0. The first mismatch starts at column 0 in each example. All three reach column 48 at tick 8.',17,sub)
    for x,color,s in [(38,ink,'Black'),(136,'#dbe4e6','White'),(234,warm,'First mismatch'),(420,honey,'Later mismatch')]:
        box(x,96,14,14,color,2)
        text(x+22,108,s,15)
    text(1060,108,'The dot in each mismatch shows its actual colour.',15,sub,400,'end')
    for n,((rows,z),name) in enumerate(zip(examples,('Six each tick','Three, then nine','Nine, then three'))):
        left,top,step = 98, 176+213*n,14
        text(38,top-31,name,19,ink,700)
        text(1060,top-31,'Column   →',14,sub,500,'end')
        text(38,top-6,'Tick',13,sub,600)
        for j in [-8]+list(range(0,61,6)):
            text(left+step*(j+8)+6,top-6,str(j).replace('-','−'),13,sub,400,'middle')
        for t,row in enumerate(rows):
            y = top+step*t
            text(52,y+11,t,13,sub,400,'middle')
            first = True
            for i in range(-8,61):
                x = left+step*(i+8)
                colour = ink if row[i]=='1' else '#dbe4e6'
                if row[i] == tile(t,i,z):
                    box(x,y,13,13,colour,1)
                else:
                    box(x,y,13,13,warm if first else honey,1)
                    fill = ink if row[i]=='1' else 'white'
                    out.append(f'<circle cx="{x+6.5}" cy="{y+6.5}" r="3" fill="{fill}"/>')
                    first = False
        if n < 2:
            box(37,top+150,1025,1,'#c8d5d9')
    text(37,787,'Each panel compares 69 columns of a finite Rule 30 history with its own phase of the same repeating pattern.',15,sub)
    text(37,812,'The boundary describes agreement with a pattern. A change to one cell still travels at most one place per tick.',15,sub)
    out.append('</svg>')
    path.write_text('\n'.join(out)+'\n')
