"""Generate the verifier version using the kit's pinned git objects. No posting."""
import subprocess
import sys
from pathlib import Path

src = Path(__file__).resolve().parent
main = '9673e6dfe6f653561346140733ca489bde9324b7'
name = 'Rule30CalendarBreaks'
edge = subprocess.check_output([
    'git', '-C', sys.argv[1], 'show',
    main + ':lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean'
], text=True).splitlines()
print('''import Ruliology.CellularAutomata.Rule30Prize

/-! The verifier lacks Rule30EdgeLocation by Trevor Cappallo and OpenAI Codex.
We use lines 24–289 of the kit at 9673e6d. New proofs begin in Rule30CalendarBreaks. -/
open Ruliology.CellularAutomata''')
print('\n'.join(edge[23:289]).replace('namespace Ruliology.CellularAutomata.',
                                      'namespace Rule30Submission.'))
print('end Rule30Submission.Rule30EdgeLocation')
body = (src / (name + '.lean')).read_text().split('@[expose] public section', 1)[1]
tail = 'end Ruliology.CellularAutomata.' + name
body = body.replace(tail, (src / 'PortalExtras.lean').read_text() + '\n' + tail)
print(body.replace('Ruliology.CellularAutomata.' + name, 'Rule30Submission.' + name).rstrip())
