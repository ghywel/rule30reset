"""claudeM5 (S72 assembly, after S71's): derive the portal source Rule30Submission.lean from the kit module Rule30EventRecord.

usage: python3 -I portal_form.py MODULE.lean KIT_LEAN_DIR PIN_LEAN_DIR REACH > Rule30Submission.lean
MODULE.lean is the kit module, KIT_LEAN_DIR the lean/ directory of a checkout at the kit commit of the pull request,
PIN_LEAN_DIR that of the verifier's kit, and REACH the declarations the headlines reach (reach_all.txt, from reach.lean).
Nothing is carried. Every kit declaration the headlines reach must be in the verifier's kit with the same text, up to
white space and docstrings. The source is the module's own text inside the namespace Rule30Submission.
"""
import collections, re, sys
NS = 'Ruliology.CellularAutomata.'
IMPORTS = ['P2Bridge', 'ParametricStripCertificates', 'Window']
GEN = re.compile(r"\.(match_\d+|eq_\d+|eq_def|proof_\d+|rec|casesOn|mk|noConfusion|ctorIdx|recOn|below|brecOn|"
                 r"congr_simp|induct|inj|injEq|sizeOf_spec|instDecidableEq\w+)(\b|_)|\._")
HEAD = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:public |private |protected |noncomputable )*"
                  r"(?:theorem|def|abbrev|structure|inductive|instance) ([^\s:({\[]+)")
TOP = re.compile(r"^(?:/-!|section\b|end\b|namespace\b|open\b|variable\b|include\b|set_option\b|attribute\b|universe\b|/--)")


def decls(path):
    """{full name: text} of a source file"""
    lines = open(path).read().split('\n'); stack = []; out = {}; i = 0
    while i < len(lines):
        l = lines[i]
        m = re.match(r'(?:public )?namespace (\S+)', l)
        if m: stack.append(m.group(1))
        elif re.match(r'(?:@\[expose\] )?(?:public )?(?:noncomputable )?section\b', l): stack.append(None)
        elif re.match(r'end\b', l) and stack: stack.pop()
        if l.startswith('/-'):
            while '-/' not in lines[i]: i += 1
        else:
            h = HEAD.match(l)
            if h:
                j = i + 1
                while j < len(lines) and not HEAD.match(lines[j]) and not TOP.match(lines[j]): j += 1
                out['.'.join(x for x in stack if x) + '.' + h.group(1)] = re.sub(r'\s+', ' ', ' '.join(lines[i:j])).strip()
                i = j - 1
        i += 1
    return out


src, kit, pin, reach = sys.argv[1:5]
used = collections.defaultdict(set)
for l in open(reach):
    m, name = l.split()
    if not GEN.search(name): used[m].add(name)
own = NS + 'Rule30EventRecord'
total = 0
for m in sorted(set(used) - {own}):
    f = '/' + m.replace('.', '/') + '.lean'
    old, new = decls(pin + f), decls(kit + f)
    for n in sorted(used[m]):
        base = n if n in new else n.rsplit('.', 1)[0]  # a constructor or a field
        assert base in new, ('not found in the kit', n)
        assert old.get(base) == new[base], ('differs from the verifier\'s kit', n)
        total += 1
s = open(src).read()
body = s[s.index('/-!'):]
assert body.count('@[expose] public section\n\n') == 1
body = body.replace('@[expose] public section\n\n', '').replace('namespace ' + NS[:-1] + '\n', '').replace('\nend ' + NS[:-1], '').rstrip()
out = '\n'.join(f'import Ruliology.CellularAutomata.Rule30{m}' for m in IMPORTS) + f'''

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

{body}

end Rule30Submission
'''
sys.stdout.write(out)
print(f'{total} kit declarations used, all in the verifier\'s kit with the same text; carried 0; quotes', out.count('"'),
      'backslashes', out.count('\\'), 'lines', out.count('\n'), 'bytes', len(out.encode()), file=sys.stderr)
