"""Read the blocks and all lead changes of the R385 scan, using integer bounds."""
from pathlib import Path
import sys
from error import slices,ceil
B=65536
top=int(sys.argv[3])
assert top%B==0
W1,W2=497613141,1329772468
Y1,Y2=-38471510923440,9368246548568
period=2*(W2-W1)
target=W2+period
def row(w):return ceil(w*1000,757)
def margin(i):return i*1000/(64*757)
print('Period of sine through both extrema in rows',period*1000/757)
print('Offset, amplitude',margin(Y2+Y1)/2,margin(Y2-Y1)/2)
end=None
for line in Path(sys.argv[2]).read_text().splitlines():
    a=line.split()
    if a[0]=='lead':
        w=int(a[1]);i=int(a[-1]);print('start of lead',w,row(w),'black' if i>0 else 'white')
    elif a[0]=='end' and int(a[1])==top:
        end=list(map(lambda x:int(x,0),a[1:]));break
assert end
w,a,b,m,i=end
q=sum([2,0,1,-2][2*((a>>t)&1)+((b>>t)&1)] for t in range(64))
assert i!=0
def limit(h):
    if i<0:return 10*i+(10*m+4*(q+128))*h+64*h*(h+1)
    return -i-m*h+32*h*(h+1)
l,r=0,1
while limit(r)<0:r*=2
while r-l>1:
    d=(l+r)//2
    if limit(d)<0:l=d
    else:r=d
print('scan ends',w,'last covered height',row(w+1)-1,'model',margin(i),'per row',m/64)
print('last boundary Q64',q,'extra widths with same leader',l,'first open model height',row(w+r))
counts={}
picks=sorted([target, W1, W2, 1171096582, 1509772168]+[s*757000000 for s in (3,4,8,16,32,64,90,94,100,110,128,150,160,180)])
longest={1:(0,0),-1:(0,0)}
start={1:None,-1:None}
last=0
for w,lo,hi,I0,I in slices(sys.argv[1],top):
    while picks and picks[0]<=w:
        n=picks.pop(0)
        z=w-n
        low=max(I0+(B-z)*lo,I-z*hi)
        high=min(I0+(B-z)*hi,I-z*lo)
        assert low<=high
        if n in (W1,W2):assert low<=(Y1 if n==W1 else Y2)<=high
        print('width',n,'height',row(n),'D model between',low*1000//(64*757),ceil(high*1000,64*757))
    for s in (1,-1):
        if (lo>=0 if s==1 else hi<=0):
            if start[s] is None:start[s]=w-B+1
            if w-start[s]>longest[s][1]-longest[s][0]:longest[s]=start[s],w
        else:start[s]=None
    last=w
assert last==top and I==i
for s,(a,b) in longest.items():print('certified run of bins with M sign or zero',s,a,b,'heights',row(a),row(b+1)-1)
