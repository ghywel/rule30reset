"""claudeM5 (S60 assembly): put the README rows of the S60 kit commit in place.
usage: python3 -I rows.py KIT/lean/README.md [PORTAL_ID]   (without an id the rows carry the placeholder R30-ID)
"""
import sys
f = sys.argv[1]; ID = sys.argv[2] if len(sys.argv) > 2 else 'R30-ID'
s = open(f, encoding='utf-8').read()
BY = ('Contributed by Gareth Herbert with Claude (Anthropic) and GPT (OpenAI) as Rule 30 Prize submission '
      f'[{ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{ID}). | ')
cover = ('| `Rule30GateCover` | 2026-12-24 | A finite check that bounds, over all right halves, the words that site `1` shows at '
 'the white ticks beside an alternating wall. The rows are infinite, so there is no strip edge with free inputs. A set of rows '
 'is a node of one shared decision diagram read from the wall outwards. `leads` checks that a white and a black tick take one '
 'set into another, and `leads_sound` proves it. Each state has a set, a next state for each colour of site `1` and an integer '
 'weight. If state 0 is the set of all rows and the weights pay for the exits at rate `p/q`, at most `(weight 0 / lo)·(p/q)^m` '
 'words of length `m` are read (`gates_count`). This holds for every table that passes. `Rule30Certificates.GateCover` is one, '
 'at rate `11/10`. ' + BY + '`leads_sound`, `first_sound`, `gates_count` |')
count = ('| `Rule30WesternGateCount` | 2026-12-24 | How many western words an alternating centre allows. A gate word is the word of '
 'site `1` at successive white ticks, beside any right half. The western words of length `n` in histories whose centre '
 'alternates, white first, are exactly as many as the gate words of length `(n+1)/2` (`western_words_eq`). '
 '`gateCount (a+b) ≤ gateCount a * gateCount b`, so a bound at one length is a rate at every length (`rate_of_length`). At most '
 '`800000 · 1.1^m` gate words have length `m` (`gateCount_le`). Hence an alternation from `T` on leaves at most '
 '`1600000 · 1.1^((n+1)/2)` western words of length `n` from `T` on (`late_count_le`), a rate of `√1.1` per cell against '
 '`√1.303` in `Rule30WesternLegalBudget`, with no waiting time. Any such rate gives a growth test and a pair-density test for '
 'period two (`no_period_two_of_growth`, `no_period_two_of_pairs`). At `11/10`, eventual period two is excluded if the seed\'s '
 'vocabulary eventually doubles every fourteen cells, or if Galindo\'s `Rule30TerminalCensus` has one disjoint pair per '
 'twenty-nine positions at unbounded widths. The tests for every period need four cells (`Rule30DrivenSevenCell`) and one pair '
 'per eight (`Rule30SevenCellChannel`). Neither hypothesis is proved for the seed. The gate reading of the west is Tigran '
 'Nersissian\'s (`Rule30WesternGateBudget`). ' + BY + '`western_words_eq`, `gateCount_add`, `rate_of_length`, `gateCount_le`, '
 '`late_count_le`, `vocabulary_le_words`, `no_period_two_of_growth`, `no_period_two_of_pairs`, `no_period_two_of_doubling`, '
 '`one_in_twentynine` |')
data = ('| `GateCover` | `Rule30WesternGateCount` | A table for `Rule30GateCover` at rate `11/10`: 1,198 states and one shared '
 'decision diagram of 37,480 nodes over the first 23 cells, with integer weights. |')
for r in (cover, count): assert len(r) <= 1900, len(r)
assert '`Rule30GateCover` |' not in s
lines = s.split('\n')
at = next(i for i, l in enumerate(lines) if l.startswith('| `Rule30WesternLegalBudget` |'))
lines[at + 1:at + 1] = [cover, count]
at = next(i for i, l in enumerate(lines) if l.startswith('| `WesternObserver` | `Rule30WesternObserver` |'))
lines.insert(at + 1, data)
at = next(i for i, l in enumerate(lines) if l.startswith('| `Rule30Certificates/WesternObserver` | 21 s |'))
lines.insert(at + 1, '| `Rule30Certificates/GateCover` | 10 s | 0.8 GB |')
at = next(i for i, l in enumerate(lines) if l.startswith('| `Rule30TerminalHearing` |'))
new = '`vocabulary_at_density`, `growth_gap`'
assert lines[at].endswith('` |') and new not in lines[at]
lines[at] = lines[at][:-2] + ', ' + new + ' |'
open(f, 'w', encoding='utf-8').write('\n'.join(lines)); print('rows', len(cover), len(count), len(lines[at]))
