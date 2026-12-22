"""Static research figures from all rows. Arguments as in phases.py. Output in cwd."""
import numpy as np
import sys
from pathlib import Path

p=np.fromfile(sys.argv[1],'<u4').reshape(-1,3)[:,0].astype('int64')
t=np.arange(1,len(p)+1)
assert len(p)==2**23
strips=np.loadtxt(sys.argv[2],delimiter=',',skiprows=1,dtype=np.int64)
ink='#14344a'
teal='#007263'
blue='#406ac1'
grey='#627486'

def line(x,y,X,Y,c='#dce3e9',width=1):
    buf.append(f'<path d="M{x:.2f},{y:.2f} L{X:.2f},{Y:.2f}" stroke="{c}" stroke-width="{width}"/>')

def text(x,y,s,c=ink,size=15,anchor='start',weight=400):
    buf.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" font-weight="{weight}" fill="{c}" text-anchor="{anchor}">{s}</text>')

def begin(title,sub):
    global buf
    buf=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 390" font-family="Helvetica, Arial, sans-serif" role="img">',
         f'<title>{title}</title><desc>{sub}</desc><rect width="920" height="390" fill="#ffffff"/>']
    text(20,32,title,ink,22,weight=600)
    text(20,58,sub,grey,15)

def save(file):
    Path(file).write_text('\n'.join(buf+['</svg>'])+'\n')

begin('Black share of individual rows as the pyramid grows',
      'Each tick band doubles in length. Thin bars span every row, thick bars the middle 95%. Dots mark the last row.')
x=lambda j:122+92*(j-15)
y=lambda f:205-127*f
for v in [-.8,-.4,0,.4,.8]:
    text(78,y(v)+5,f'{50+v:.1f}%',anchor='end')
    line(88,y(v),890,y(v),grey if v==0 else '#dce3e9')
for j in range(15,24):
    a,b=2**(j-1),2**j
    v=100*(p[a:b]/(2*t[a:b]+1)-.5)
    m,l,h,M=np.quantile(v,[0,.025,.975,1])
    line(x(j),y(m),x(j),y(M),grey,2)
    line(x(j),y(l),x(j),y(h),teal,12)
    buf.append(f'<circle cx="{x(j):.1f}" cy="{y(v[-1]):.2f}" r="4" fill="#ed9d25"/>')
    text(x(j),351,f'{b:,}',ink,13,'middle')
text(466,379,'Final tick of each band',grey,14,'middle')
save('bands.svg')

begin('Which colour wins depends on the tick modulo 32',
      'Black-majority rows, ticks 4,194,305–8,388,608. Each phase contains exactly 131,072 rows.')
x=lambda j:80+26*j
y=lambda f:308-2.05*f
for f in [0,25,50,75,100]:
    line(64,y(f),902,y(f),grey if f==50 else '#dce3e9')
    text(55,y(f)+5,str(f)+'%',anchor='end')
for cut in strips.reshape(-1,32,4)[-1:]:
    A,C=cut[0,:2]
    for j in range(32):
        m=2*p[A+(j-1)%32:2*A:32]-2*t[A+(j-1)%32:2*A:32]-1
        f=100*(m>0).mean()
        g=100*(m>2*cut[j,3]-C).mean()
        line(x(j),y(f),x(j),y(g),'#aabdc8',1.8)
        buf.append(f'<rect x="{x(j)-3.6}" y="{y(g)-3.6:.2f}" width="7.2" height="7.2" fill="{blue}"/>')
        buf.append(f'<circle cx="{x(j)}" cy="{y(f):.2f}" r="5" fill="{teal}"/>')
        text(x(j),332,str(j),ink,13,'middle')
        if j in (18,19):
            text(x(j) if j==18 else x(j)+25,y(f)-10 if j==18 else y(f)+3,f'{f:.1f}%',teal,14,"middle",600)
text(22,369,'●  Whole row',teal,15,weight=600)
text(172,369,'■  Excluding the first 3,175,456 western cells',blue,15,weight=600)
text(898,369,'Tick modulo 32',grey,14,'end')
save('phases.svg')
