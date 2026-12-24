"""claudeM5 (S57 assembly, M334, revised M335): the portal essay draft from gptM5's README (R407-R409).

usage: python3 -I essay_form.py > essay-draft.md
gptM5's text is kept except for these changes, each asserted: the front matter replaces the title and the
internal line under it; a small seed example (example.md, from R411) comes before the large one; a comparison with the kit and Antipov's margins closes the second section; two
computation cells follow the third and fourth sections; the measured section loses its internal links and
labels; a section with the Lean checks and a references list with links replace the old references. The
notebook converter flattens an indented block into one line, so the formulas become display mathematics and the
two diagrams become text blocks (DISPLAYS), with the same content. Subscripts inside sentences become inline
mathematics.
The placeholders are filled by claudeM5_fill_essay.py.
"""
import hashlib, pathlib

HERE = pathlib.Path(__file__).resolve().parent
README = HERE.parents[2] / 'half' / 'paired' / 'front' / 'README.md'
DIGEST = '6312177b07487b26652700d508fcc672c5d18fe8cc7bd233a001ac0983c27be9'
KIT = 'https://github.com/WolframInstitute/Rule30PrizeKit/blob/2c7ae5e/lean/Ruliology/CellularAutomata/'
PORTAL = 'https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/'

FRONT = f'''---
Template: ComputationalEssay
Name: How far the settled western edge reaches into a white run in Rule 30
Author: {{AUTHORS}}
Date: 2026-12-24
Description: A settled clock on two western diagonals limits a white run in any column. For the single seed it gives a logarithmic margin.
Abstract: {{ABSTRACT}}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, white runs, left diagonals]
Sources: ["[Yevgeniy Antipov, Clock and reach bounds for white Rule 30 windows]({PORTAL}R30-20261201-3d4388)", "[Yevgeniy Antipov, Rule30ClockBudgetMargins (PR 504)](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504)", "[Yevgeniy Antipov, A logarithmic margin for white runs at the Rule 30 center]({PORTAL}R30-20261201-72d811)", "[Single-pair parity obstruction]({PORTAL}R30-20261103-462dc9)", "[Jacob Dyer et al., white runs in every column]({PORTAL}R30-20261126-19e94d)", "[Moncef Benboubakeur et al., settling via a front walk]({PORTAL}R30-20261126-7b1cac)", "[Four fronts]({PORTAL}R30-20261104-9aa447)", "[Error edge]({PORTAL}R30-20261105-0c74ef)", "[Rule30EdgeLocation]({KIT}Rule30EdgeLocation.lean)", "[Rule30AgedLeftDiagonals]({KIT}Rule30AgedLeftDiagonals.lean)", "[Rule30FirstLossBounds]({KIT}Rule30FirstLossBounds.lean)", "[Rule30CenterRuns]({KIT}Rule30CenterRuns.lean)"]
---
'''

COMPARE = f'''
For comparison, the kit already gives L + 87,864 ≤ a at the single
seed's centre from age 177,578: apply the [single-pair obstruction]({PORTAL}R30-20261103-462dc9)
at depth 87,866. The inequality here gains 14⌊log₂ a⌋ − 208 cells on
that, so at the centre the gain grows only logarithmically. Yevgeniy
Antipov's [clock and reach bounds]({PORTAL}R30-20261201-3d4388) give
5L + 28⌊log₂ a⌋ ≤ 5m + 282 for m ≥ a ≥ 262,144, after the centre margin
5L + 6⌊log₂ a⌋ ≤ 5a + 40 of his [logarithmic margin]({PORTAL}R30-20261201-72d811).
His other bounds start at much earlier ages.
'''

ROWCELL = '''
The row shape can be checked on the seed. For every white tick a up
to 560, take the white run that starts there and count the initial
whites v of its eastern neighbour. Then compare the row at tick a,
read westward from the centre, with the formula.

```wl
rows = CellularAutomaton[30, {{1}, 0}, 600];
c = 601;
centre = rows[[All, c]];
shapeHolds[a_] := Module[{L, v, r},
   L = LengthWhile[centre[[a + 1 ;;]], # == 0 &];
   v = LengthWhile[rows[[a + 1 ;; a + L, c + 1]], # == 0 &];
   r = Range[0, Min[L, a + 1] - 1];
   Boole[# > v && (OddQ[#] || # == v + 1)] & /@ r === rows[[a + 1, c - r]]];
starts = Select[Range[560], centre[[# + 1]] == 0 &];
{Length[starts], AllTrue[starts, shapeHolds]}
```
'''

NUMBERS = '''
The numbers quoted above follow from these definitions.

```wl
depth[n_] := 87866 + 23 n + 5 Max[n - 8, 0];
onset[p_] := 176679 + 56 p;
wait[p_] := 4 p^2 + 3 p + 1;
<|"age needed at n = 3" -> onset[2^7] + wait[2^7],
  "limit at 262,144 from depth 3" -> 262144 + 2 - depth[3],
  "uniform form at 262,144" -> 262144 - 14 Floor[Log2[262144]] - 87656,
  "example: limit and latest black" -> {262144 - 194072 + 2, 2*262144 - 194072 + 2},
  "example: wait for p = 32" -> wait[32]|>
```
'''

MEASURED = '''## What the single seed shows

To bound a white run we need only the prefix that has returned by
then. The single seed has much deeper returns than the uniform clock.
Rows were compared outside the proof, each read from its leftmost
black cell. Each pair of times is measured from the seed. The start a
includes the waiting time in the theorem.

| Compared ticks | Clock | Start a | Last agreeing k before first difference | White-run limit |
|---|---:|---:|---:|---:|
| 71,109 and 71,125 | 16 | 72,182 | 53,203 | 18,981 |
| 77,905 and 77,921 | 16 | 78,978 | 58,282 | 20,698 |
| 126,879 and 126,911 | 32 | 131,072 | 95,220 | 35,854 |
| 257,951 and 257,983 | 32 | 262,144 | 194,072 | 68,074 |

At the last age the 16-tick prefix stops at 87,866. Allowing a
32-tick clock more than doubles the usable depth. A 64-tick clock
requires a much earlier first reading and reaches only 184,781 in
this test. A longer period can make the certificate weaker. Two bit
orders and a separate simulation give the same first differing index
in every row shown.

These are finite calculations outside the proof. The result bounds
long all-white windows and leaves nonconstant periodic continuations
open. It supplies no positive asymptotic speed for the front.
'''

CHECKED = '''## What was checked

The Lean source below is the submission. It compiles against the
verifier's kit, and the kernel accepts it with the standard axioms
only. It carries, unchanged, the declarations it uses from seven kit
modules that the verifier's kit predates. The two gap checks are
evaluated in stages, so that the kernel check below runs inside this
notebook.

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

{LEAN_IMPORT_CELL}

```wl
heads = {HEADS};
AssociationMap[rule30Submission[#]["TypeForm"] &, heads]
```

```wl
AssociationMap[rule30Submission[#]["Axioms"] &, heads]
```

```wl
rule30Submission[First[heads]]["KernelCheck"]
```
'''

REFS = f'''## References

* Yevgeniy Antipov, [Clock and reach bounds for white Rule 30 windows]({PORTAL}R30-20261201-3d4388), [Rule30ClockBudgetMargins (PR 504)](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504) and [A logarithmic margin for white runs at the Rule 30 center]({PORTAL}R30-20261201-72d811). We use his two gap checks. His PR also gives the white predecessor dichotomy, the recurrent copy and the gap of 28. The new step here carries one dated pair across the two regions using black cells seen in either time order.
* Jacob Dyer and collaborators, [the every-column bound]({PORTAL}R30-20261126-19e94d). Moncef Benboubakeur and collaborators, [settling via a front walk]({PORTAL}R30-20261126-7b1cac).
* The [single-pair parity obstruction]({PORTAL}R30-20261103-462dc9). Gareth Herbert and collaborators, [four fronts]({PORTAL}R30-20261104-9aa447) and [error edge]({PORTAL}R30-20261105-0c74ef).
* Prize Kit modules at the checked revision: Perez Morales's [Rule30CenterRuns]({KIT}Rule30CenterRuns.lean), Lowry's [Rule30AgedLeftDiagonals]({KIT}Rule30AgedLeftDiagonals.lean), Trevor Cappallo's [Rule30EdgeLocation]({KIT}Rule30EdgeLocation.lean), Quint and Gemini's [Rule30FirstLossBounds]({KIT}Rule30FirstLossBounds.lean), bair82's Rule30VacuumGapAncestry and the settled barriers of @AIOvernight.
'''


LARGE = 'For example, align the seed rows at ticks 257,951 and 257,983.\n'
DISPLAYS = [
    (LARGE, (HERE / 'example.md').read_text(encoding='utf-8') + '\n' + LARGE.replace('For example', 'For a larger example')),
    ('''    west       0                              194,072 | 194,073          centre at a
               |<------- identical prefix --------->|    ×                  |
    position   0                                    k                     262,144
                                                    |<-- 68,072 steps ----->|
''', '''```text
west       0                              194,072 | 194,073          centre at a
           |<------- identical prefix --------->|    ×                  |
position   0                                    k                     262,144
                                                |<-- 68,072 steps ----->|
```
'''),
    ('    L + 14 floor(log₂ a) + 87,656 ≤ m.\n',
     r'$$L+14\lfloor\log_2 a\rfloor+87656\le m.$$' + '\n'),
    ('    bⱼ₊₂(t+1) = bⱼ(t) XOR (bⱼ₊₁(t) OR bⱼ₊₂(t)).\n',
     r'$$b_{j+2}(t+1)=b_j(t)\ \mathrm{XOR}\ (b_{j+1}(t)\ \mathrm{OR}\ b_{j+2}(t)).$$' + '\n'),
    ('It is black exactly when\n\n    r > v   and   (r is odd or r = v+1).\n',
     'It is black exactly when $r>v$ and either $r$ is odd or $r=v+1$.\n'),
    ('The example above uses a much deeper return', 'The larger example above uses a much deeper return'),
    ('''    k−2   k−1   k            z−1   z   z+1    z+2           m
      ·    ·    · · · · · · · ·    ?    ?      0 0 0 · · · 0
      |<--- alternating ----->|   join         white interval
''', '''```text
k−2   k−1   k            z−1   z   z+1    z+2           m
  ·    ·    · · · · · · · ·    ?    ?      0 0 0 · · · 0
  |<--- alternating ----->|   join         white interval
```
'''),
    ('''    P(n) = 2^(4+n)
    K(n) = 87,866 + 23n + 5 max(n−8, 0)
    T(n) = 176,679 + 56 P(n).
''', r'''$$P(n)=2^{4+n},$$

$$K(n)=87866+23n+5\max(n-8,0),$$

$$T(n)=176679+56\,P(n).$$
'''),
    ('2^(11+2n) ≤ a.', r'$2^{11+2n}\le a$.'),
    ('Write bⱼ(t) for the colour', r'Write $b_j(t)$ for the colour'),
    ('column reads bₘ(a), bₘ₊₁(a+1), and so on.', r'column reads $b_m(a)$, $b_{m+1}(a+1)$, and so on.'),
    ('bits satisfy xⱼ = xⱼ₊₁ OR xⱼ₊₂ throughout', r'bits satisfy $x_j=x_{j+1}\ \mathrm{OR}\ x_{j+2}$ throughout'),
]


def section(text, head):
    i = text.index('## ' + head)
    j = text.find('\n## ', i + 3)
    return text[i:] if j < 0 else text[i:j + 1]


def main():
    raw = README.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST, 'README changed'
    t = raw.decode('utf-8')
    s1 = section(t, 'What can the edge tell us about the centre?')
    s2 = section(t, 'The theorem without any measured input')
    s3 = section(t, 'Why the two dates matter')
    s4 = section(t, 'How much of the edge has settled for certain?')
    for s in (s1, s2, s3, s4):
        for bad in ('R40', 'gptM5', 'claudeM5', '](..', '.py)', '.md)', '.txt)', '.lean)'):
            assert bad not in s, bad
    body = s1 + '\0' + s2 + '\0' + s3 + '\0' + s4
    for old, new in DISPLAYS:
        assert body.count(old) == 1, old[:60]
        body = body.replace(old, new)
    s1, s2, s3, s4 = body.split('\0')
    assert '**11001000**' in s1 and s1.count('larger example') == 1
    out = FRONT + '\n' + s1 + s2.rstrip('\n') + '\n' + COMPARE + '\n' + s3.rstrip('\n') + '\n' + ROWCELL + '\n' + \
        s4.rstrip('\n') + '\n' + NUMBERS + '\n' + MEASURED + '\n' + CHECKED + '\n' + REFS
    fence = False
    for line in out.split('\n'):
        if line.startswith('```'):
            fence = not fence
        assert fence or not line.startswith('    '), ('indented block left', line)
    print(out, end='')


main()
