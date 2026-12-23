"""Static scientific figure. Supply the scan.csv path as argument."""
import csv,sys
ink='#142d40'
muted='#506879'
teal='#007968'
red='#b1462e'
def x(t): return 101+t*344
def y(d): return 224-d*.429
def label(a,b,txt,size=16,color=ink,weight=400,align="start"):
    print(f'<text x="{a:g}" y="{b:g}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{align}">{txt}</text>')
def line(a,b,c,d,color='#d9e2e7',dash='none'):
    print(f'<path d="M{a:g} {b:g} L{c:g} {d:g}" stroke="{color}" stroke-dasharray="{dash}"/>')
print('''<svg xmlns="http://www.w3.org/2000/svg" width="1140" height="716" viewBox="0 0 1140 716">
<title>Estimated accumulated lead in the Rule 30 pyramid</title>
<desc>With a constant advancing front and a balanced remainder, black briefly leads from about 1.55 to 1.99 billion rows, before the period doubles to 64.</desc>
<rect width="1140" height="716" fill="#fbfcfd"/>
<g font-family="Helvetica Neue,Arial,sans-serif">''')
label(50,41,'Can black catch up before the next doubling?',29,ink,700)
label(50,72,'Western estimate of the accumulated black minus white count, in billions of cells',19,muted)
for d in range(-800,201,200):
    line(101,y(d),1080,y(d),muted if not d else '#dce3e8')
    label(86,y(d)+5,str(d).replace('-','−'),15,muted,400,'end')
for t in (0,.5,1,1.5,2,2.5):
    line(x(t),y(-800),x(t),y(-800)+7,muted)
    label(x(t),594,str(t),15,muted,400,'middle')
label(580,620,'Pyramid height in billions of rows',16,ink,500,'middle')
points={0:0}
for row in csv.DictReader(open(sys.argv[1])):
    w=int(row['width'])
    if w%1048576==0 or row['record']=='Ichange':
        points[w]=int(row['I64'])/64
p=' '.join(f'{x(w/757000000):.1f},{y(d/757000000):.1f}' for w,d in sorted(points.items()))
print(f'<polyline points="{p}" stroke="{teal}" fill="none" stroke-width="3.4" stroke-linejoin="round"/>')
for t,name in [(1.547023226,'1.55'),(1.994415017,'1.99')]:
    print(f'<circle cx="{x(t)}" cy="224" r="5" fill="{red}"/>')
    label(x(t)+(22 if t<1.8 else -22),252,name,17,red,700,'middle')
label(705,120,'Black leads by about 193 billion',17,teal,600,'middle')
label(331,422,'White leads by',17,teal,600,'middle')
label(331,444,'about 794 billion',17,teal,600,'middle')
label(121,195,'Black ahead',16,ink,600)
label(281,260,'White ahead',16,ink,600)
pos=x(2.785259785)
line(pos,130,pos,567,red,'5 4')
label(pos-11,146,'Period 64 settles',16,red,600,'end')
label(pos-11,169,'2.785 billion',16,red,400,'end')
line(49,642,1091,642)
label(50,670,'Model only. The front advances 0.757 wheels per tick. The remaining cells contribute zero on balance.',16,muted)
label(50,695,'The direct census check covers the first 31.7 million rows. The period-64 date comes from Cappallo, Theorem 2.',16,muted)
print('</g></svg>')
