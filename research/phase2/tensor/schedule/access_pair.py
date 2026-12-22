"""Exact cone test with the entry prefix fixed. Temporary LRAT files only."""
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
from branch_returns import PIVOT, readings, replay, check


def instance(starts, gaps):
    # One selector for each possible first visit, independent of earlier visits.
    end = max(starts) + 56
    clauses = []
    nv = 0

    def allocate(n):
        nonlocal nv
        nv += n
        return list(range(nv-n+1, nv+1))

    def bit(v, b):
        return v if b else -v

    def force(xs, value, gate=()):
        for j in range(18):
            clauses.append([*gate, bit(xs[j],(value >> j) & 1)])

    xs = allocate(end+18)
    rows = [xs]
    force(xs,49415)
    for t in range(end):
        ys = allocate(len(xs)-1)
        drive = allocate(1)[0]
        clauses.append([bit(drive,t%2)])
        for j,y in enumerate(ys):
            a,b,c = (xs[j-1] if j else drive),xs[j],xs[j+1]
            for z in range(8):
                # Input different from z OR child equals entry z of Rule 30.
                clauses.append([-bit(a,z&4),-bit(b,z&2),-bit(c,z&1),bit(y,30&(1<<z))])
        xs = ys
        rows.append(xs)
    selectors = allocate(len(starts))
    clauses.append(selectors)
    for t,s in zip(starts,selectors):
        force(rows[t],PIVOT,[-s])
        force(rows[t+56],PIVOT,[-s])
        if gaps:
            for j,b in enumerate(readings(gaps)):
                clauses.append([-s,bit(rows[t+2*j][0],b=='1')])
    return (f'p cnf {nv} {len(clauses)}\n'+''.join(
        ' '.join(map(str,c))+' 0\n' for c in clauses)).encode()


def digest(path):
    h = sha256()
    with path.open('rb') as stream:
        for block in iter(lambda:stream.read(1024*1024), b''):
            h.update(block)
    return h.hexdigest()


def refuse(starts, gaps):
    with tempfile.TemporaryDirectory() as tmp:
        cnf, proof = [Path(tmp)/name for name in ('input.cnf','proof.lrat')]
        cnf.write_bytes(instance(starts,gaps))
        result = subprocess.run(['cadical','--quiet','--lrat','--no-binary',cnf,proof],
                                capture_output=True)
        check(result.returncode==20)
        for checker, target in [('lrat-check',b'c VERIFIED'),('cake_lpr',b's VERIFIED UNSAT')]:
            result = subprocess.run([checker,cnf,proof],capture_output=True)
            check(result.returncode==0 and target in result.stdout.splitlines())
        print(min(starts),max(starts),gaps or 'any',digest(cnf),digest(proof),flush=True)


if __name__=='__main__':
    refuse(range(58,94,2),None)
    refuse(range(94,114,2),'555553')
    for t,gaps,x in [(94,'555355',0x81ddfa26f0c0df7d09c3b10f55bb40f9138910c107),
                     (114,'555553',0x4924925cd5f79bcc5b1666221f83e6e403d4c107)]:
        states = replay(x,t+56)
        check(states[0]==49415 and states[t]==states[-1]==PIVOT)
        check(''.join(str(z&1) for z in states[t::2])==readings(gaps))
        print('attained',t,t+56,gaps,hex(x))
