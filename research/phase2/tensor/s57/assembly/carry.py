"""claudeM5 (S57 assembly, M334): the kit declarations the portal form must carry.
usage: python3 -I carry.py REACH_MAIN.tsv REACH_PIN.tsv > carry-base.txt
REACH_MAIN.tsv is reach.lean's list for the kit form compiled at kit main; REACH_PIN.tsv the same names looked up
at the verifier's pin. A reached constant is carried when it is absent at the pin; one present there must be
identical (kind, type and value hashes), or this stops. Generated names are folded into their declaration."""
import re, sys
main = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(sys.argv[1]) if l.strip()}
pin = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(sys.argv[2]) if l.strip()}
GEN = re.compile(r'^(match_\d+|proof_\d+|eq_\d+|eq_def|induct|rec|recOn|casesOn|mk|noConfusion|noConfusionType|brecOn|'
                 r'below|_unary|_sunfold|eq_unfold|fun_cases|mutual_induct|_proof_\d+|_auxLemma|ctorIdx|sizeOf_spec|'
                 r'injEq|inj|\d+)$')
base = set()
for n, p in pin.items():
    if p[1] != 'ABSENT':
        assert p[2:5] == main[n][2:5], ('differs at the pin', n)
        continue
    u = re.sub(r'^_private\.[\w.]+?\.0\.', '', n)
    parts = u.split('.')
    while parts and GEN.match(parts[-1]):
        parts.pop()
    base.add('.'.join(parts))
print('\n'.join(sorted(base)))
