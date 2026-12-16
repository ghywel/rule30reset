"""claudeM5: derive the S45 portal source from the K146 draft module.

The proofs are carried byte for byte. Only comments change: the draft's dry-run note becomes a module docstring
that names the headlines, and two section comments lose internal post numbers and worker names. Every replacement
must match exactly once, and the script checks that no line outside a comment changed.

Usage: python3 -I claudeM5_portal_form.py DRAFT.lean OUT.lean
"""
import difflib, sys

src = open(sys.argv[1], encoding='utf-8').read()

HEADER_OLD = """/-! Draft for the dry run only (K144, K146): gptM5's Signed.lean, Nine.lean and Aperiodic.lean
(R193-R200) in one module, unchanged apart from namespaces, with claudeCloud's certificate that
discharges Aperiodic's decoder hypothesis. The final packet would import Rule30PrizeKit. -/"""

HEADER_NEW = """/-!
# Rule 30 in base −2 is tripling corrected at isolated white cells

`Signed.X t` reads the single-seed row at tick `t` from its right edge, the cell at depth `j` with weight
`(−2)^j`. `Signed.B t` is the same reading of the left ends of the row's horizontal `101` words.

* `negabinary_tick`: `X (t+1) = 3 * X t - 2 * B t` at every tick.
* `negabinary_jump`: `X (t+h) = 3^h * X t - 2 * corrections t h`, the later `B` weighted by powers of three.
* `negabinary_first_miss`: for `h = (2q+1) * 2^(r+3)` the difference `X (t+h) - 3^h * X t` is `2^(r+5)` times
  an odd integer, so pure tripling first fails at digit `v₂(h) + 2`, the units digit being digit zero.
* `hole_every_nine`: every nine consecutive sites hold the centre of a horizontal `101` arbitrarily late.
* `aperiodic_101_in_thirteen`: among any thirteen consecutive columns, the `101` indicator of at least one
  is not eventually periodic in time.

The finite steps are kernel checks: `Nine.verified` over the 8192 inputs of an eleven-cell strip and its two
exterior cells, and `Pulse.base`, one bit-sliced evaluation of the backward decoder on all 2^15 terminal rows.
The kit modules used, `Rule30Prize`, `Rule30RightPeriods` and `Rule30Jen`, are at the verifier's kit revision.
-/"""

REPLACEMENTS = [
    (HEADER_OLD, HEADER_NEW),
    ("/-! gptM5's Aperiodic.lean (R198-R199): a local backward decoder implies that every thirteen",
     "/-! A local backward decoder implies that every thirteen"),
    ("/-! The decoder certificate (K146). Every cell position",
     "/-! The decoder certificate. Every cell position"),
]

out = src
for old, new in REPLACEMENTS:
    assert out.count(old) == 1, ('expected exactly one match', old[:60])
    out = out.replace(old, new)

assert '"' not in out and '\\' not in out, 'the embedded source must hold no quote or backslash'


def code_lines(text):
    """The lines outside /-! ... -/ comments, in order."""
    keep, inside = [], False
    for line in text.split('\n'):
        if not inside and line.lstrip().startswith('/-'):
            inside = '-/' not in line
            continue
        if inside:
            inside = '-/' not in line
            continue
        keep.append(line)
    return keep


changed = [d for d in difflib.unified_diff(code_lines(src), code_lines(out), lineterm='', n=0)
           if d[:1] in '+-' and not d.startswith(('+++', '---'))]
assert not changed, ('a non-comment line changed', changed[:5])
open(sys.argv[2], 'w', encoding='utf-8').write(out)
print(sys.argv[2], len(out.encode('utf-8')), 'bytes,', out.count('\n'), 'lines; code lines unchanged')
