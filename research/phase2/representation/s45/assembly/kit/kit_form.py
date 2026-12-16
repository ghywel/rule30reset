"""claudeM5: write the kit form of portal entry S45 (Rule 30 in base −2 is tripling corrected at isolated white
cells) as one catalogue module with two certificate modules, and list it.

usage: python3 -I kit_form.py PORTAL_SOURCE KIT_ROOT [PORTAL_ID]

PORTAL_SOURCE is the packet's Rule30Submission.lean. Its proofs are carried byte for byte. What changes:
the imports become the module system's `public import`s of the two catalogue modules the proofs use; the module
docstring states the claim and the method for the catalogue; the namespaces `Rule30Submission.Signed`, `.Nine`,
`.Pulse` and `Rule30Submission` move under `Ruliology.CellularAutomata.Rule30NegabinaryTripling`; one comment
loses the name of a generator script that is not in the kit. As the kit asks of large kernel-checked data, the
two certificate blocks go in modules of their own under `Rule30Certificates/`, whole namespaces at a time:
`NegabinaryNine` (namespace `Nine`) and `NegabinaryDecoder` (namespace `Pulse`). The catalogue module
`Rule30NegabinaryTripling` keeps `Signed` and the five headline theorems. Then the module's `public import` goes at the end of
lean/Ruliology.lean, its row at the end of the table *Added in the kit* in lean/README.md, with `{PORTAL_ID}`
left in the credit line unless PORTAL_ID is given, the two data modules at the head of *Certificate data*, and the
catalogue count in Rule30PrizeKit.lean is raised to the number of module files.
"""
import difflib, re, sys
from pathlib import Path

src_path, kit = Path(sys.argv[1]), Path(sys.argv[2])
portal_id = sys.argv[3] if len(sys.argv) > 3 else None
NAME = 'Rule30NegabinaryTripling'
ROOT = 'Ruliology.CellularAutomata.' + NAME
HERE = Path(__file__).resolve().parent

DOC = """/-!
# Rule 30 in base −2 is tripling corrected at isolated white cells

Start Rule 30 from one black cell. `Signed.X t` reads the row at tick `t` from its right edge, the cell at depth
`j` with weight `(−2)^j`; `Signed.B t` is the same reading of the left ends of the row's horizontal `101` words.

* `negabinary_tick`: `X (t+1) = 3 * X t - 2 * B t` at every tick. In this base one step of Rule 30 is
  multiplication by three, corrected only at isolated white cells: the coefficient `2 + z` of the adjacent black
  pairs in the general place-value identity vanishes at `z = −2`. The proof gives each shared edge of the row a
  small term (`Signed.local_balance`); the two copies of each edge cancel and white padding removes the ends.
* `negabinary_jump`: `X (t+h) = 3^h * X t - 2 * Signed.corrections t h`, the later `B` weighted by powers of three.
* `negabinary_first_miss`: for `h = (2q+1) * 2^(r+3)` the difference `X (t+h) - 3^h * X t` is `2^(r+5)` times an
  odd integer, at every starting tick: pure tripling first fails at digit `v₂(h) + 2`, the units digit being
  digit zero. The first `r+6` places of the row return with period `2^(r+3)` by `Rule30RightPeriods`, and
  `3^h - 1` has exactly `v₂(h) + 2` factors of two.
* `hole_every_nine`: every nine consecutive sites hold the centre of a horizontal `101` arbitrarily late. On an
  eleven-cell strip with arbitrary exterior, a step that avoids `101` on both rows lowers an integer rank or keeps
  it and lets the first ten cells force their next values (`Nine.verified`, a kernel check over the 8192 inputs).
  Permanent avoidance would make two adjacent columns periodic, against `Rule30Jen`.
* `aperiodic_101_in_thirteen`: among any thirteen consecutive columns, the `101` indicator of at least one is not
  eventually periodic in time. Six consecutive `101` records of the thirteen interior sites of a fifteen-cell
  window, with its next terminal state (the first fourteen cells and the OR of the last two), determine the
  terminal state one tick earlier (`Pulse.decoder`). The finite step is one bit-sliced evaluation (`Pulse.base`):
  each cell of all 32,768 terminal rows sits in one integer, and lemmas read one bit of it back as the statement
  for one row. If all thirteen streams were eventually periodic, a repeated sampled state and the decoder would
  give two adjacent periodic columns, against `Rule30Jen`.

Neither band result singles out a particular column, the centre included.
-/"""

CA = 'Ruliology.CellularAutomata.'
CERT_DOCS = {
    'Nine': """/-! The nine-site band of `Rule30NegabinaryTripling`. On an eleven-cell strip with arbitrary exterior cells, a
step that avoids a horizontal `101` on both rows lowers a ten-bit rank (`ranks`) or keeps it and lets the first ten
cells force their next values (`predict`). `verified` checks this law by `decide +kernel` over all 8192 inputs of
the strip and its two exterior cells; `nine` then excludes permanent avoidance with `Rule30Jen`. -/""",
    'Pulse': """/-! The thirteen-stream band of `Rule30NegabinaryTripling`. `thirteen` reduces aperiodicity of some `101`
indicator among thirteen consecutive columns to a backward decoder (`Decoder`) by pigeonhole and `Rule30Jen`.
`decoder` proves the decoder at every column: six consecutive `101` records of the thirteen interior sites of a
fifteen-cell window, with its next terminal state (the first fourteen cells and the OR of the last two), determine
the terminal state one tick earlier. Its finite step `base` is one bit-sliced evaluation by `decide +kernel`: each
cell position of all 32,768 terminal rows is one bit of one integer, and the lemmas after it read one bit back as
the statement for one row and tie rows to Rule 30's cells. -/""",
}
# module, its imports, the namespace blocks of the portal source it carries
FILES = [
    ('Rule30Certificates.NegabinaryNine', [CA + 'Rule30Jen'], ['Nine']),
    ('Rule30Certificates.NegabinaryDecoder', [CA + 'Rule30Jen'], ['Pulse']),
    (NAME, [CA + 'Rule30RightPeriods', CA + 'Rule30Jen', CA + 'Rule30Certificates.NegabinaryNine',
            CA + 'Rule30Certificates.NegabinaryDecoder'], ['Signed', '']),
]

text = src_path.read_text(encoding='utf-8')
head_end = text.index('\n-/\n') + 4
head, body = text[:head_end], text[head_end:]
assert head.startswith('import Ruliology.CellularAutomata.Rule30Prize\n') and '# Rule 30 in base −2' in head

EDITS = [('/-! Generated by nine.py. A width-eleven strip', '/-! A width-eleven strip', 1)]
for old, new, count in EDITS:
    assert body.count(old) == count, old
    body = body.replace(old, new)

# Cut the body into its four namespace blocks, each with the comment just above it.
blocks, order = {}, []
for m in re.finditer(r'(?:/-![^\n]*(?:\n(?!namespace)[^\n]*)*?-/\n+)?namespace Rule30Submission(\.(\w+))?\n'
                     r'.*?\nend Rule30Submission(?:\.\w+)?\n', body, re.S):
    key = m.group(2) or ''
    blocks[key] = m.group(0)
    order.append(key)
assert order == ['Signed', 'Nine', 'Pulse', ''], order
assert ''.join(blocks[k] for k in order).replace('\n', '') == body.replace('\n', ''), 'text outside the blocks'


def rename(block):
    out, n = [], 0
    for line in block.split('\n'):
        m = re.match(r'^(namespace|end) Rule30Submission(\.\w+)?\s*$', line)
        if m:
            line = f'{m.group(1)} {ROOT}{m.group(2) or ""}'
            n += 1
        out.append(line)
    assert n == 2
    return '\n'.join(out)


modules = {}
for module, imports, keys in FILES:
    part = '\n'.join(rename(blocks[k]).strip('\n') + '\n' for k in keys)
    assert 'Rule30Submission' not in part, 'a reference to the portal namespace is left'
    for bad in ('sorry', 'native_decide', 'decide +native', 'bv_decide', '#eval', '#print', 'axiom ', 'K14',
                'gptM5', 'claudeCloud', 'claudeM5', 'R19', 'R20', 'nine.py'):
        assert bad not in part, (module, bad)
    doc = DOC if module == NAME else CERT_DOCS[keys[0]]
    modules[module] = ('module\n\n' + ''.join(f'public import {i}\n' for i in imports) + '\n' + doc +
                       '\n\n@[expose] public section\n\n' + part)
    target = kit / 'lean' / (CA + module).replace('.', '/')
    target = target.with_suffix('.lean')
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(modules[module], encoding='utf-8')
    print(f'{target.relative_to(kit)}: {len(modules[module].splitlines())} lines')
module = ''.join(modules[m] for m, _, _ in FILES)


def code(t):
    keep, inside = [], False
    for line in t.split('\n'):
        if not inside and line.lstrip().startswith('/-'):
            inside = '-/' not in line
            continue
        if inside:
            inside = '-/' not in line
            continue
        if re.match(r'^(namespace|end) ', line) or line.startswith(('import ', 'public import ', 'module')):
            continue
        if line.strip() in ('@[expose] public section', ''):
            continue
        keep.append(line)
    return keep


expected = ''.join(blocks[k] for _, _, keys in FILES for k in keys)
diff = [d for d in difflib.unified_diff(code(expected), code(module), lineterm='', n=0)
        if d[:1] in '+-' and not d.startswith(('+++', '---'))]
assert not diff, ('a proof line changed', diff[:5])
print('proof lines unchanged across the three modules')

# The kit root states the catalogue's module count: the .lean files under lean/Ruliology.
count = sum(1 for _ in (kit / 'lean' / 'Ruliology').rglob('*.lean'))
kr = kit / 'Rule30PrizeKit.lean'
k = kr.read_text(encoding='utf-8')
m = re.search(r'the whole catalog, (\d+) modules', k)
assert m and int(m.group(1)) in (count - len(FILES), count), (m and m.group(1), count)
kr.write_text(k.replace(m.group(0), f'the whole catalog, {count} modules'), encoding='utf-8')
print(f'Rule30PrizeKit.lean: catalogue count {m.group(1)} -> {count}')

root = kit / 'lean' / 'Ruliology.lean'
r = root.read_text(encoding='utf-8')
anchor = 'public import Ruliology.CellularAutomata.Rule30RecordTruncations\n'
line = f'public import {ROOT}\n'
if line not in r:
    assert r.count(anchor) == 1
    r = r.replace(anchor, anchor + line)
    root.write_text(r, encoding='utf-8')
print('lean/Ruliology.lean: import listed')

readme = kit / 'lean' / 'README.md'
t = readme.read_text(encoding='utf-8')
row = (HERE / 'kit_row.md').read_text(encoding='utf-8').strip('\n')
if portal_id:
    assert re.fullmatch(r'R30-\d{8}-[0-9a-f]{6}', portal_id)
    row = row.replace('{PORTAL_ID}', portal_id)
if f'| `{NAME}` |' not in t:
    i = t.index('| `Rule30RecordTruncations` |')
    j = t.index('\n', i) + 1
    assert t[j:].startswith('\n## Certificate data'), 'the table no longer ends after Rule30RecordTruncations'
    t = t[:j] + row + '\n' + t[j:]
CERT_ROW = ('| `NegabinaryNine`, `NegabinaryDecoder` | `Rule30NegabinaryTripling` | Ten-bit ranks and forced next faces '
            'for all 8,192 inputs of an eleven-cell strip and its two exterior cells, for steps that avoid a horizontal '
            '`101`; one bit-sliced evaluation of the backward decoder on all 32,768 terminal rows of a fifteen-cell '
            'window, with the lemmas that read one row back and tie rows to Rule 30\'s cells |')
if '| `NegabinaryNine`' not in t:
    head = '| Data | For | What it checks |\n|---|---|---|\n'
    assert t.count(head) == 1
    t = t.replace(head, head + CERT_ROW + '\n')
readme.write_text(t, encoding='utf-8')
print('lean/README.md: row added' + ('' if portal_id else ' with {PORTAL_ID} to fill') + '; certificate data listed')
