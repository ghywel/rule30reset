"""Second program for the tight fronts, written from the definition on strings: which words of L cells can stand at an
unlocked front for ever while nothing is lost against the credit? Prints the number for each L and stops when none is left."""
import sys
LOCK = ('1000111100', '1000111010')
def credit(w):
    return 4 if w[:10] == '1000111011' else 2 if w[:5] == '10001' or w[:10] == '0000010001' else 0
def step(w):                                   # cells 0..n-1 beside a black cell -> cells 0..n-2 one tick later
    p = '1' + w
    return ''.join('1' if (p[i] == '1') != (p[i+1] == '1' or p[i+2] == '1') else '0' for i in range(len(w) - 1))
def moves(w, L):                               # (move, next word) for each choice of the cells that matter
    z = step(w); j = 0
    while z[j:j+2] == '01': j += 2
    assert j <= 4
    out = []
    for e in range(2 ** (j + 1)):
        a = w + format(e, '0%db' % (j + 1)); z = step(a); out.append((j, z[j:j+L]))
    return out
S = {format(v, '010b') for v in range(1024)}
S = {w for w in S if w[:2] != '01' and w not in LOCK}
L = 10
while S and L <= int(sys.argv[1]):
    edges = {w: [n for j, n in moves(w, L) if j + credit(n) == credit(w) + 2] for w in S}
    while True:
        keep = {w for w in S if any(n in S for n in edges[w])}
        if len(keep) == len(S): break
        S = keep
    print(L, len(S), flush=True)
    S = {w + b for w in S for b in '01'}; L += 1
