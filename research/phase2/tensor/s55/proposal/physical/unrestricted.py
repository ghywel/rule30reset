"""Sharp outer lengths at the two shortest breaks, without any component assumption.

Run python3 -I unrestricted.py, with cadical, lrat-check and cake_lpr on PATH.
No data files. Every sample is the first eastern bit before one 0111 block,
site +1 is bit zero and all reported phases refer to local starts 0 and 15.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("assertions required")
M = "1001001000000000101000000000"
CASES = [
    (18, 17, 2, 63604551256640895000224363917998270024644530317788621),
    (2, 5, 3, 3831238852164722145895867567868019119164153429088206808),
]

def word(p, q, left, right):
    # Two matching 28-sample windows starting at 0 and 15. Extend outwards.
    assert all(M[(p+i)%28] == M[(q+i-15)%28] for i in range(15,28))
    return ''.join(M[(p+i)%28] if i < 15 else M[(q+i-15)%28] for i in range(-left,43+right))

def verify(p, q, left, right, seed):
    w = word(p, q, left, right)
    templates = {(M+M)[j:j+28] for j in range(28)} | {'0'*28}
    assert [i-left for i in range(len(w)-27) if w[i:i+28] not in templates] == list(range(1,15))
    assert [i-left for i in range(len(w)-28) if w[i] != w[i+28]] == [0,1,4,10,13,14]
    x = seed
    for a in w:
        assert x&1 == int(a)
        for c in (0,1,1,1):
            x = (2*x+c) ^ (x | (x>>1))
    print('attained', p, q, left, right, seed, w, flush=True)

def formula(w,width=1):
    # T ticks. Width T+width at tick 0, ending with width sites at tick T.
    # There is no constraint at all on the initial row except the first reading.
    T = 4*(len(w)-1)
    row = list(range(1, T+width+1))
    n = len(row)
    clauses = []
    for tick in range(T+1):
        if tick%4 == 0:
            clauses.append([row[0] if w[tick//4]=='1' else -row[0]])
        if tick == T:
            break
        new = list(range(n+1, n+len(row)))
        n += len(new)
        for i,v in enumerate(new):
            for code in range(8):
                l,m,r = code>>2, (code>>1)&1, code&1
                if i==0 and l != int(tick%4 != 0):
                    continue
                # The clause says exactly: if these parents occur, v has the Rule 30 output.
                body = [-row[i] if m else row[i], -row[i+1] if r else row[i+1]]
                if i:
                    body.append(-row[i-1] if l else row[i-1])
                body.append(v if (30>>code)&1 else -v)
                clauses.append(body)
        row = new
    assert 2*n==(T+1)*(T+2*width) and len(clauses)==len(w)+4*T*T+8*T*(width-1)
    return (f'p cnf {n} {len(clauses)}\n' + ''.join(' '.join(map(str,c))+' 0\n' for c in clauses)).encode()

def exclude(p,q,left,right,make_cnf=formula):
    w=word(p,q,left,right)
    with TemporaryDirectory() as temp:
        cnf=Path(temp)/'in.cnf'
        proof=Path(temp)/'out.lrat'
        cnf.write_bytes(make_cnf(w))
        result=subprocess.run(['cadical','--quiet','--lrat','--no-binary',cnf,proof],capture_output=True)
        assert result.returncode==20
        for checker,line in [('lrat-check',b'c VERIFIED'), ('cake_lpr',b's VERIFIED UNSAT')]:
            res=subprocess.run([checker,cnf,proof],capture_output=True)
            assert res.returncode==0 and line in res.stdout.splitlines(),res.stdout[-150:]
        print('excluded',p,q,left,right,w, 'CNF',sha256(cnf.read_bytes()).hexdigest(),'LRAT',sha256(proof.read_bytes()).hexdigest(),'both verified',flush=True)

if __name__ == '__main__':
    for p,q,L,seed in CASES:
        verify(p,q,L,L,seed)
        exclude(p,q,L+1,0)
