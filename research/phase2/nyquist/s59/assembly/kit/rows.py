"""claudeM5 (S59 assembly): put the README rows of the S59 kit commit in place.
usage: python3 -I rows.py KIT/lean/README.md [PORTAL_ID]   (without an id the row carries the placeholder R30-ID)
"""
import sys
f = sys.argv[1]; ID = sys.argv[2] if len(sys.argv) > 2 else 'R30-ID'
s = open(f, encoding='utf-8').read()
row = ('| `Rule30WesternCut` | 2026-12-24 | What the settled western wheels contribute to a column\'s black–white balance. '
 'Write black as +1 and white as −1. On any row the balance is twice the signed count of `100` and `000` on the backward '
 'rays of `Rule30AntitheticGreenAndTauberian`, plus a rest. Here the rays stop at the moving diagonals J and J+1, so the '
 'count uses only diagonals after J. If diagonals J and J+1 have period P from tick S, P even, every 2P later ticks add '
 '±(A_J − A_{J+1}) to the rest, where A is a diagonal\'s alternating sum over one period. The rest is bounded exactly when '
 'A_J = A_{J+1}. If diagonal J settles to white and diagonal J+1 then changes colour every p ticks, p even, the cuts at J, '
 'J+1 and J+2 leave at most p+1 over every later window of every column, and at most 2S+3p+J+7+D+2D² from tick 0, where D is '
 'the column\'s distance from the edge. Every row with a leftmost black cell has such J beyond any depth, with S ≤ 2^(J+1) '
 'and p ≤ 2^J. Along any choice of them with 2^J(n) = o(n), constant or growing, a column has density one half exactly when '
 'the count after the cut is o(n). For the single seed this is an equivalent form of Problem 2, which remains open. Uses '
 '`Rule30LeftAntiPeriod.white_period_or_antiperiodic` and `Rule30RootedWhiteReturns.escapes_clock`. Contributed by Gareth '
 'Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google) as Rule 30 Prize submission '
 f'[{ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{ID}). | `prefix_drift`, `rest_bounded_iff`, '
 '`doubling_window`, `doubling_total`, `exists_doubling`, `doubling_early`, `balance_along`, `balance_slow`, '
 '`problem2_iff_beyond` |')
assert '`Rule30WesternCut` |' not in s and s.endswith('|\n') and len(row) <= 1900, len(row)
s += row + '\n'
a = '`problem2_dyadic_mantissa_ray_equivalence` |'
assert s.count(a) == 1
s = s.replace(a, a[:-2] + ', `spin_step`, `spin_ray` |')
print('row', len(row)); open(f, 'w', encoding='utf-8').write(s)
