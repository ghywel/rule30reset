"""claudeM5 (S58 assembly, M339): put the README rows of the S58 kit commit in place.
usage: python3 -I rows.py KIT/lean/README.md [PORTAL_ID]   (without an id the rows carry the placeholder R30-ID)
"""
import sys
f = sys.argv[1]; ID = sys.argv[2] if len(sys.argv) > 2 else 'R30-ID'
B = 'https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/'
s = open(f, encoding='utf-8').read()


def r(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)


credit = (f'Contributed by Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google) as Rule 30 Prize '
          f'submission [{ID}]({B}{ID}).')
rows = [
 '| `Rule30BlackClockReach` | 2026-12-24 | Black runs in any column, by a settled western clock. Rows are read from their '
 'leftmost black cell. If k ≥ 3 and diagonals k−1 and k repeat with period 1 ≤ p ≤ 2^e from T, a black run of length L along a fixed '
 'column, starting at age a and distance m from the edge, satisfies 5L+3k ≤ 3m+23 when 5(T+(2e+9)p)+m ≤ 5a+k and '
 'k+10p+10 ≤ m. Equal prefixes through k at T and T+p suffice. With `Rule30ClockReach.boundary`, '
 '5L+84(⌊log₂ a⌋−⌊log₂⌊log₂ a⌋⌋)+262699 ≤ 3m for every configuration with a leftmost black cell when a ≤ 2m, m ≤ 2a and '
 'm+1048576 ≤ 5a, and at the single seed\'s centre from a = 262144. The clock crosses more diagonals in each lap, after '
 f'the batch transfer of [Wan Jiawen, Gemini Helium and GPT 6.3 Astra]({B}R30-20261224-00ce85), who proved the first '
 'logarithmic margin at the seed\'s centre. Uses `Rule30AlternatingPreimageSync.black_tail_sync` and '
 f'`Rule30EdgeLocation.locate`. {credit} | `black_run_of_pair`, `black_run_of_return`, `black_forced_disagreement`, '
 '`black_run_log`, `every_column_black`, `seed_black_log` |',
 '| `Rule30CoupledClockEntry` | 2026-12-24 | Earlier coupled entry for `0011`, `001` and `011`. Let a row be white left of '
 '−W and black at −W, with left diagonals k−1 and k of period p from T. At a later date S it cannot agree through depth H '
 'with a spatially periodic row whose leftward diagonals are white for at most w ticks once H+k ≥ W+S+2w, for any spatial '
 'period, w and p, when S is late enough (`periodic_row_of_pair`). Write B = 28(⌊log₂ T⌋−⌊log₂⌊log₂ T⌋⌋) and let '
 'T ≥ 262144. The elapsed time that forces entry falls to W+T−B−87536 for `0011` (`Rule30PeriodFourCoupled0011`), '
 'W+T−B−87480 for `001` (`Rule30PeriodThreeCoupled001`) and W+T−B−87084 for `011` (`Rule30PeriodThreeCoupledEntry`), in '
 'the phases of those theorems. Under `011` a constant gate lasts r periods only if 3r+B+87541 ≤ W+T. Exclusion of an '
 f'eventual `0011`, `001` or `011` remains open. {credit} | `periodic_row_of_pair`, `periodic_row_stop`, '
 '`coupled_enters_0011_log`, `centre_0011_coupled_log`, `skeleton_0011_coupled_log`, `constant_gate_011_log`, '
 '`coupled_enters_001_log`, `centre_001_coupled_log`, `centre_free_001_coupled_log`, `coupled_enters_011_log`, '
 '`centre_011_coupled_log`, `centre_free_011_coupled_log` |',
 '| `Rule30DrivenClockWindow` | 2026-12-24 | Masked periodic windows of any Rule 30 west, with any dynamics east of the '
 'centre. If the leftmost black cell starts at −d and the centre and the masked column `c ∨ e` keep period p > 0 on '
 '[a, b), then b+14⌊log₂ a⌋+87558 ≤ 2a+28p+2p·4^p+d for every a ≥ 2^(2p+18). '
 '`Rule30DrivenLogWindow.leftmost_masked_margin_log_three` has coefficient 3 and starts later. The clock of '
 '`Rule30ClockReach` either crosses the next diagonals, and `Rule30EdgeLocation.locate` ends the match, or leaves one '
 'diagonal black for good (`Rule30ClockReach.prefix_or_anchor`), and Dusty Galindo\'s `Rule30ReusableWire` ends it. '
 f'{credit} | `leftmost_masked_margin_log_fourteen`, `free_masked_margin_log_fourteen`, `free_wheels` |',
]
lines = s.split('\n')
at = [i for i, l in enumerate(lines) if l.startswith('| `Rule30ClockReach` |')]
assert len(at) == 1 and not any('`Rule30BlackClockReach` |' in l for l in lines)
s = '\n'.join(lines[:at[0] + 1] + rows + lines[at[0] + 1:])
# modules this commit extends: new public names, and one shorter sentence where a row would pass 1,900 characters
r('`advance`, `boundary`, `run_at`,', '`settled_tile`, `lap`, `climb`, `prefix_or_anchor`, `log_rung`, `advance`, `boundary`, `run_at`,')
r(' Uses `Rule30EdgeLocation.locate`, `Rule30ErrorEdge.agree_after`, `Rule30ForcingSets.periodic_pair_black` and '
  '`Rule30CenterRuns.preRow_step`.', ' The clock lemmas `settled_tile`, `lap`, `climb` and `prefix_or_anchor` apply to any row.')
r(' Under these tests no row has alternating triples ending at every i with k ≤ i < z and a white interval from z+2 to m, '
  'for any z ≥ k.', ' Under these tests no row alternates from k to z and is white from z+2 to m (`forbidden_row`).')
r(' The proofs decide Boolean identities on a window of at most nine wheels.',
  ' Every such array comes from a configuration (`exists_configuration`).')
r(' Black-parent absorption is the recruiting step of `Rule30HealingBound`; white-parent memory appears inside '
  '`Rule30UniversalLeftSide.child_white`; the exact interior Boolean criterion is `Rule30LightCone.rule_flip_right_iff`.',
  ' Related laws appear in `Rule30HealingBound`, `Rule30UniversalLeftSide` and `Rule30LightCone`.')
r('`agree_step`, `agree_after`, `edge_le`,', '`agree_step`, `agree_after`, `exists_configuration`, `edge_le`,')
r('| `coupled_enters_001_exact`, `coupled_enters_001`,', '| `coupled_outside_001_forces_west_ether`, `coupled_enters_001_exact`, `coupled_enters_001`,')
r('`centre_001_coupled`, `centre_free_001_coupled` |', '`centre_001_coupled`, `centre_free_001_of_trap`, `centre_free_001_coupled` |')
r('`centre_011_coupled`, `centre_free_011_coupled`,', '`centre_011_coupled`, `centre_free_011_of_trap`, `centre_free_011_coupled`,')
r('`leftmost_masked_window_at`, `restarted_masked_window_at` |', '`leftmost_masked_window_at`, `restarted_masked_window_at`, `shift_to_edge` |')
for l in s.split('\n'):
    if any(l.startswith(f'| `Rule30{m}` |') for m in ('BlackClockReach', 'CoupledClockEntry', 'DrivenClockWindow',
            'ClockReach', 'ErrorEdge', 'PeriodThreeCoupled001', 'PeriodThreeCoupledEntry', 'DrivenLogWindow')):
        print(l.split('`')[1], len(l))
open(f, 'w', encoding='utf-8').write(s)
