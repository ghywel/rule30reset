"""Exact right-to-left inversion of the repeated fastest four-step schedule.
Words are encoded as ordinary binary integers with westernmost bit highest.
"""
def from_string(s):
    return int(s,2)
layers=[['1000111011'],['1000100100','1000100110','1000100101'],['1111100000','1111011110','1111011101'],['0000010001']]
layers=[set(map(from_string,a)) for a in layers]

def invert(y,n,j,carry):
    # Pad the output with j settled sites, then use each bit of this output.
    if j: y|=5<<n
    u=carry
    for i in range(n+j-1):
        u|=(((y>>i)&1)^int((u>>i)&3!=0))<<(i+2)
    x=u
    if ((y>>(n+j-1))&1)!=1^int(x>>(n+j-1)!=0):return None
    return x

if __name__=='__main__':
    v=layers[0]
    n=10
    for i in range(1,61):
        j=4 if i%4 in (0,3) else 0
        m=n+j+1
        w=set()
        for a in v:
            for c in range(4):
                b=invert(a,n,j,c)
                if b is not None and b>>(m-10) in layers[-i%4]:
                    w.add(b)
        print(i,j,m,len(w),flush=True)
        if not w or len(w)>250000:break
        v=w;n=m
