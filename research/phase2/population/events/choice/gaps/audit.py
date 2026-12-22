"""Physical context counts, growth and swap thresholds. See proof.md."""
import argparse
import hashlib
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from pysat.solvers import Solver


def require(ok):
    if not ok:
        raise RuntimeError("audit failed")


def cone(n, black):
    # The first sample arrives at tick 0 or 1. Row t needs only the sites
    # 1 through L-t, ending with the one bit at the final white sample.
    length = 2*n - 1 + black
    clauses, gate = [], []
    v = 0
    for t in range(length):
        row = range(v + 1, v + 1 + length - t)
        v += len(row)
        centre = (black + t) % 2
        if not centre:
            gate.append(row[0])
        if t:
            for j, y in enumerate(row):
                for a, b, c in product((0, 1), repeat=3):
                    if j == 0 and a != 1 - centre:
                        continue
                    left = [(-1)**a * prev[j-1]] if j else []
                    output = a ^ (b | c)
                    clauses.append(left + [(-1)**b * prev[j], (-1)**c * prev[j+1],
                                           y if output else -y])
        prev = row
    return v, clauses, gate


def pins(word, gate):
    require(len(word) == len(gate))
    return [j if ch == '1' else -j for ch, j in zip(word, gate)]


def replay(seed, word, black):
    # Independent literal truth table. Site +1 is the low bit.
    length = 2*len(word) - 1 + black
    row = [(seed >> j) & 1 for j in range(length)]
    read = ''
    for t in range(length):
        centre = (black + t) % 2
        if not centre:
            read += str(row[0])
        x = [centre] + row
        row = [(30 >> (4*a + 2*b + c)) & 1 for a,b,c in zip(x,x[1:],x[2:])]
    require(read == word)


def filter_words(words, black):
    n = len(next(iter(words)))
    v, clauses, gate = cone(n, black)
    real = set()
    with Solver(name='cadical195', bootstrap_with=clauses) as sat:
        for word in sorted(words):
            if sat.solve(assumptions=pins(word, gate)):
                seed = sum(1 << (j-1) for j in sat.get_model() if 1 <= j <= 2*n-1+black)
                replay(seed, word, black)
                real.add(word)
    return real


def certify_absent(words, black, folder, label):
    # At least one selector is true. Each selected word fixes every gate.
    # An unsatisfiability proof covers the entire set of refused words.
    v, clauses, gate = cone(len(next(iter(words))), black)
    selectors = []
    for word in sorted(words):
        v += 1
        selectors.append(v)
        clauses.extend([[-v, k] for k in pins(word, gate)])
    require(selectors)
    clauses.append(selectors)
    text = f'p cnf {v} {len(clauses)}\n' + ''.join(
        ' '.join(map(str, clause)) + ' 0\n' for clause in clauses)
    cnf, proof = folder / (label + '.cnf'), folder / (label + '.lrat')
    cnf.write_text(text)
    run = subprocess.run(['cadical','--quiet','--lrat','--no-binary',cnf,proof],
                         capture_output=True)
    require(run.returncode == 20)
    for name, message in [('lrat-check', b'c VERIFIED'), ('cake_lpr', b's VERIFIED UNSAT')]:
        run = subprocess.run([name,cnf,proof],capture_output=True)
        require(run.returncode == 0 and message in run.stdout.splitlines())
    print(label, 'LRAT twice', 'CNF SHA256', hashlib.sha256(cnf.read_bytes()).hexdigest(),
          flush=True)


def growth(label, words, lower):
    # Remove sources and sinks. The remaining graph is verified strongly
    # connected. Its paths encode overlapping words with no choice of labels.
    edges = {(s[:-1], s[1:]) for s in words}
    while True:
        keep = {u for u,v in edges} & {v for u,v in edges}
        new = {(u,v) for u,v in edges if u in keep and v in keep}
        if new == edges:
            break
        edges = new
    idx = {s:j for j,s in enumerate(sorted(keep))}
    for reverse in [True,False]:
        A = [[] for _ in keep]
        for u,v in edges:
            a,b = (v,u) if reverse else (u,v)
            A[idx[a]].append(idx[b])
        seen = set()
        stack = [0]
        while stack:
            i = stack.pop()
            if i not in seen:
                seen.add(i)
                stack.extend(A[i])
        require(len(seen) == len(keep))
    h = [1 for _ in A]
    for _ in range(1000):
        h = [sum(h[j] for j in row) for row in A]
    scale = 10**14
    for i,row in enumerate(A):
        require(lower*h[i] < scale*sum(h[j] for j in row) < (lower+1)*h[i])
    print(label, len(words), 'words, core', len(keep), 'vertices', len(edges), 'edges,',
          lower,'< 10^14 x growth <',lower+1,flush=True)


def block(choice):
    return ''.join('1'+'0'*(int(g)-1) for g in choice+'355553555')


def swaps(W, B, folder):
    choices = ['35','53']
    for x,y in product(choices,repeat=2):
        s = block(x) + block(y)
        # All 29-sample W windows and all 28-sample B windows. A trailing
        # unconstrained black tick is immaterial.
        require(all(s[i:i+29] in W for i in range(49)))
        shorter = {w[:-1] for w in B}
        require(all(s[i:i+28] in shorter for i in range(49)))
        bad = [i for i in range(49) if s[i:i+29] not in B]
        require(bad == ([35] if y == '53' else []))
    print('57 ticks pass all swap choices. 58 first detects 53 at offset 35.', flush=True)
    # Repeating 35 gives exact 122-tick lower witnesses, including the
    # W windows by dropping the first black tick and appending a black tick.
    u = block('35') * 3
    lower = {u[i:i+61] for i in range(49)}
    require(len(lower) == 49 and filter_words(lower,1) == lower)
    # A 53 only in the first block also works. Its only differing samples
    # are 3 and 5. The R243 witness below covers the whole affected prefix.
    early = block('53') + block('35')
    replay(EARLY_MASK,early[:83],0)
    impossible = u[22:22+62]
    require(impossible == early[22:22+62])
    certify_absent({impossible}, 0, folder, 'swap35')
    print('122 ticks pass 35 after first. 123 detects 35 at offset 22.', flush=True)


def run(binary, folder):
    out = subprocess.check_output([binary,'--words'],text=True).splitlines()
    approx = [{line[2:] for line in out if line[0] == phase} for phase in 'WB']
    exact = []
    for b,label in enumerate('WB'):
        real = filter_words(approx[b],b)
        require(len(real) == [3378,3098][b])
        certify_absent(approx[b]-real,b,folder,label)
        print(label, len(approx[b]), 'relaxed,',len(real),'actual', flush=True)
        exact.append(real)
    growth('Relaxed B',approx[1],117589159358918)
    growth('Exact B',exact[1],117344231646854)
    swaps(*exact,folder)


# First right row in research/wheel/data/swap-deadline.json, bit 0 at +1.
EARLY_MASK = 487430573625026477236424570622070810199521467

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path,help='compiled check.cpp')
    parser.add_argument('--save',type=Path,help='optional directory for CNF and LRAT files')
    args = parser.parse_args()
    if args.save is not None:
        args.save.mkdir(parents=True,exist_ok=True)
        run(args.binary.resolve(),args.save)
    else:
        with tempfile.TemporaryDirectory() as d:
            run(args.binary.resolve(),Path(d))
