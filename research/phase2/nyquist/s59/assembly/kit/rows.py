"""claudeM5 (S59 assembly): put the README rows of the S59 kit commit in place.
usage: python3 -I rows.py KIT/lean/README.md [PORTAL_ID]   (without an id the row carries the placeholder R30-ID)
"""
import sys
f = sys.argv[1]; ID = sys.argv[2] if len(sys.argv) > 2 else 'R30-ID'
s = open(f, encoding='utf-8').read()
row = ('| `Rule30WesternCut` | 2026-12-24 | What the settled western wheels leave of a column\'s balance and periods. Write black '
 'as +1 and white as −1. On any row, late enough, a cell is twice a signed count of `100` and `000` on the backward ray of '
 '`Rule30AntitheticGreenAndTauberian`, plus a rest. Here the ray stops at moving diagonal J or J+1, so the count uses only '
 'diagonals after J. If diagonals J and J+1 have period P from tick S, P even, every 2P later ticks add ±(A_J − A_{J+1}) to '
 'the summed rest, where A is a diagonal\'s alternating sum over one period. The sum is bounded exactly when A_J = A_{J+1}. '
 'If diagonal J settles to white and diagonal J+1 is complemented every p ticks, p positive and even, the cuts at J, J+1 '
 'and J+2 leave at most p+1 over every later window of every column, and the count between two such cuts is at most (p+q+2)/2. Every row '
 'with a leftmost black cell has such J beyond any depth. A doubling at clock p holds from tick J·p. For such rows, along any choice with J(n)·p(n) = o(n), half density '
 'is equivalent to o(n) charge beyond the cut. After every J, a column is eventually periodic exactly when its '
 'tick-by-tick count is. For the single seed these are equivalent forms of Problems 2 and 1, which remain open. Contributed '
 'by Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google) as Rule 30 Prize submission '
 f'[{ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{ID}). | `prefix_drift`, `rest_bounded_iff`, '
 '`rest_period`, `doubling_window`, `doubling_total`, `strip_window`, `exists_doubling`, `doubling_early`, `balance_along`, '
 '`balance_slow`, `period_beyond`, `periodic_iff_beyond`, `problem1_iff_beyond`, `problem2_iff_beyond` |')
assert '`Rule30WesternCut` |' not in s and len(row) <= 1900, len(row)
lines = s.split('\n')
at = next(i for i, l in enumerate(lines) if l.startswith('| `Rule30ClockReach` |'))
lines.insert(at + 1, row)
s = '\n'.join(lines)
a = '`problem2_dyadic_mantissa_ray_equivalence` |'
assert s.count(a) == 1
s = s.replace(a, a[:-2] + ', `spin_step`, `spin_ray` |')
a = '`seventh_white_diagonal_four_way_classification` |'
assert s.count(a) == 1
s = s.replace(a, a[:-2] + ', `post_white_complement`, `per_down_all` |')
print('row', len(row)); open(f, 'w', encoding='utf-8').write(s)
