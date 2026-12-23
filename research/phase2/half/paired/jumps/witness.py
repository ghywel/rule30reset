"""Give each one-step arrival a black-edged past. Verify by forward replay."""
from arrival import pre,step
from hashlib import sha256
from pathlib import Path

def witness(f,B,T,depth):
    E=f-3
    w=[0]*(f+1)
    w[f-1]=B
    for j in range(f-2,-1,-1):
        x=w[j+2]
        w[j]=((x>>1)|((x&1)<<15))^(x|w[j+1])
    ref=[int(''.join(str((x>>t)&1) for x in w[:E+1]),2) for t in range(16)]
    assert all(x>>E==1 and step(x)==ref[(i+1)%16] for i,x in enumerate(ref))
    for d in sorted(pre(1,ref[(T-1)%16],E)):
        if d==1:continue
        y=d
        for i in range(2,depth+1):
            # Coalesced western bits already agree with the reference.
            # Among possible eastern pairs use the reference pair if possible.
            x=ref[(T-i)%16]
            y=next(pre(y,x,E))
        start=y^ref[(T-depth)%16]
        assert start>>E==1
        x=start
        for i in range(depth-1):
            x=step(x)
        assert x^ref[(T-1)%16]==d
        assert step(x)^ref[T%16]==1
        print('checkpoint',T,'depth',depth,'origin',E+1-d.bit_length(),
              'first difference at start',E+1-y.bit_length(),
              'start SHA256',sha256(format(start,'b').encode()).hexdigest(),flush=True)

if __name__=='__main__':
    print('witness.py',sha256(Path(__file__).read_bytes()).hexdigest())
    witness(53207,0x28c3,71109,1024)
    witness(58286,0x6f74,77905,1024)
