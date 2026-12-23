"""Run from this directory with a read-only census, copied checkpoint and compiled regions tool."""
from array import array
from pathlib import Path
import hashlib,json,math,sqlite3,subprocess,sys,zlib
from statistics import fmean,pstdev

root,checkpoint,program=map(Path,sys.argv[1:])
db=sqlite3.connect((root/'census.sqlite3').resolve().as_uri()+'?mode=ro',uri=True)
n=int(checkpoint.stem.split('-')[1])
s=json.loads(db.execute('SELECT state FROM checkpoints WHERE n=?',(n,)).fetchone()[0])
assert hashlib.sha256(checkpoint.read_bytes()).hexdigest()==s['sha256']
N=131072
data=[]
for end,blob in db.execute('SELECT last_n,counts FROM batches WHERE last_n>? ORDER BY last_n',(n,)):
    a=array('Q',zlib.decompress(blob))
    assert end-len(a)==n+len(data)
    data.extend(a)
    if len(data)>=N:break
assert len(data)>=N
db.close()
lines=subprocess.check_output([str(program.resolve()),str(n),str(checkpoint)],text=True).splitlines()
w=int(lines[0])
all_counts,west,east=zip(*(map(int,r.split()) for r in lines[1:]))
assert list(all_counts)==data[:1024]
assert all(west[k]==west[k%32] for k in range(len(west)))
print('start',n,'sha256',s['sha256'])
print('width at start',2*n+1,'settled',w,'rest',2*n+1-w,'strict east',n)
print('archive agrees for',len(east),'rows')
def report(name,counts,width,delta):
    v=[2*b-(width+delta*k) for k,b in enumerate(counts)]
    z=[d/math.sqrt(width+delta*k) for k,d in enumerate(v)]
    def corr(k):
        a,b=z[:-k],z[k:]
        return (fmean(x*y for x,y in zip(a,b))-fmean(a)*fmean(b))/(pstdev(a)*pstdev(b))
    def ratio(k):
        return pstdev([sum(z[j:j+k]) for j in range(0,len(z),k)]) / (math.sqrt(k)*pstdev(z))
    print(name,len(z),'mean %.3f sd %.3f scaled_sd %.5f lag1 %.5f lag32 %.5f block32 %.5f block256 %.5f total %d'%
          (fmean(v),pstdev(v),pstdev(z),corr(1),corr(32),ratio(32),ratio(256),sum(v)))
W=[west[k%32] for k in range(N)]
R=[b-a for b,a in zip(data,W)]
print('west per cycle',2*sum(W[:32])-32*w)
for k in [1024,N]:
    report('west',W[:k],w,0)
    report('rest',R[:k],2*n+1-w,2)
report('strict_east',east,n,1)
assert all(0<=r-e<=n+k+1-w for k,(r,e) in enumerate(zip(R,east)))
