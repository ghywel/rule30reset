"""Direct comparison with IntegerForm.F on the materialized synthesis, including padding."""
from synth import Builder,true


class Direct(Builder):
    def read(self,p,edge=False):
        v=super().read(p,edge)
        v.bits=bytes(p)
        return v

    def cat(self,parts):
        parts=list(parts)
        v=super().cat([b if isinstance(b,int) else type(b)(b.n,b.edits,b.moments,None) for b in parts])
        v.bits=b''.join(b'\1\2'*(self.m*b//2) if isinstance(b,int) else b.bits for b in parts)
        assert len(v.bits)==self.m*v.n
        return v

    def check(self):
        m=self.m
        b=self.read([3,2]+[1,2]*(6//2-1),True)
        for k in range(self.D+1):
            b=self.cat([b,self.synth(k,[-v for v in b.moments[k]])])
        errors=0
        for t in (0,1):
            def row(p):
                table=bytes.maketrans(bytes(range(4)),b'0101' if not p else b'0011')
                return int((b.bits+bytes([1,2,1][:p+1])).translate(table),2)
            x=row(t)
            y=row(t+1) if not t else int((b.bits+b'\1\2\1').translate(
                bytes.maketrans(bytes(range(4)),b'0101')),2)
            assert x&y&1 and y.bit_length()==x.bit_length()+1
            f=true(x)
            assert f!=y and not ((f^y)&~x) and not (x&y&((x&y)<<1))
            e=(y^f).to_bytes((y.bit_length()+7)//8,'little')
            a=y.to_bytes(len(e),'little')
            totals=[[0]*m for _ in range(self.D+1)]
            for i,byte in enumerate(e):
                while byte:
                    bit=byte&-byte
                    j=8*i+bit.bit_length()-1
                    for k in range(self.D+1):
                        totals[k][j%m]+=(1 if a[i]&bit else -1)*j**k
                    errors+=1
                    byte-=bit
            assert not any(map(any,totals))
        assert errors==b.edits
        print(m,self.D,len(b.bits)+1,errors,'both phases directly verified')


if __name__=='__main__':
    for m in (2,6):
        Direct(m,1).check()
