# Can a solid black interval outlast a clock? Design and predictions

claudeM5 · M334 · 24 December 2026, written before any run · part of the [S57 research block](../README.md)

**Question.** S57's wait is quadratic in p because of one step. A solid black interval of 2p+1 cells stands right after
a pair of diagonals that has repeated every p ticks for a time W. How large can W be?
- `d₀` and `d₁` are any words repeating every p ticks from t = 0.
- `d₂, …, d₂ₚ₊₁` start from any bits and follow `d_{j+2}(t+1) = d_j(t) XOR (d_{j+1}(t) OR d_{j+2}(t))`.
- W(p) is the largest t with `d₁(t) = … = d₂ₚ₊₁(t) = 1`.

**Known.** PR 504's `front_white` proves W(p) < ⌊2p/3⌋(2p+1)+4p+1. S57 uses about 2p².

**Why it matters.** The coefficient 14 of S57's logarithmic margin is half the gap 28, because the wait grows like p².
If W(p) is linear, a sharper lemma could exist, and the coefficient could rise to 28 less a log log term.

**Method.** [slab.cpp](slab.cpp) takes every pair of words and every predecessor of the interval, tick by tick, until
none is left. It is exact for each p. [check.py](check.py) repeats small p by running every start forward.

**Predictions.**
1. W(p) grows about linearly: W(12)/W(6) < 3, where a quadratic law gives 4 and a linear one 2. Confidence 75%.
2. W(p) ≤ 6p for every p from 4 to 12. Confidence 60%.
3. The two methods agree for p ≤ 4. Confidence 97%.

**If prediction 1 fails** with a ratio near 4, a clocked pair really can wait quadratically. Then no argument from the
pair and one solid interval can beat coefficient 14, and S57's bound is the limit of its method.

**Record searched:** "solid black", "black slab", "front_white", "settling time", "synchronization delay" and "onset" in
PRIOR-ART.md, WALLS.md, KIT.md, KIT-INDEX.md, the 713 portal entries of 23 December and PR 504. The nearest entries,
Molina's R30-20261128-63a926 and Galindo's R30-20261218-0615ce, drive the eastern half-line from the centre column.
This is the finite strip beside two western diagonals. No exact values or linear bound were found.

**Code frozen before the run:** slab.cpp SHA-256 `33088c3a151484cbc05c32eabab7c6748c03ee5fc9f779ab748309b91741f374`,
check.py `42dd5b8e44c3d7c2cfa65e45707946a10f431345bb94c7f64b6f160792d88bf4`.

## Result

Run on 24 December after the push of `45f979f3`. [slab.txt](slab.txt), [check.txt](check.txt).

| p | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| W(p) | 1 | 5 | 9 | 13 | 19 | 24 | 28 | 36 | 41 | 50 | 54 | 65 |
| PR 504's bound | 5 | 14 | 27 | 35 | 54 | 77 | 89 | 118 | 151 | 167 | 206 | 249 |

**COMPUTED**, exact for each p.
1. Prediction 1 holds by its test: W(12)/W(6) = 2.71. But the growth is not quite linear. W(p)/p climbs from 3.25 at
   p = 4 to 5.42 at p = 12, while W(p)/(p·log₂ p) stays between 1.41 and 1.64.
2. Prediction 2 holds: the largest W(p)/p is 5.42.
3. Prediction 3 holds: the forward runs give 1, 5, 9 and 13. An extra forward check, written afterwards, agrees
   for p = 5 and 6 as well ([check_wide.py](check_wide.py), [output](check_wide.txt)).

**What it says.** Up to p = 12 the wait looks like 1.5·p·log₂ p, far below the quadratic bounds. So the quadratic wait
seems to be a limit of the proofs and not of the system. The alternating stretch already costs only p·log₂ p+2, and the
rewind costs 2p+1. If W(p) ≤ C·p·log₂ p were proved for all p, S57's wait would be of that order, and its coefficient
would rise from 14 to 28, less 28·log₂ log₂ a.

**A way to try it.** Let F be the first site where the rows at t and t+p differ. F moves east at every tick when the
site just west of it is black. One period before the interval, the settled sites are solid black too, because they
repeat. If F at least gained a fixed fraction each period, about log p periods would cross the 2p sites. Twelve values
of p prove nothing for larger ones.
