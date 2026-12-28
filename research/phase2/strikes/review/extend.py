"""Combine K154 and its proof extension in a scratch directory."""
from pathlib import Path
import sys
from repair import S68, HERE, repair

out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
extra = (HERE / 'Capture.lean.inc').read_text()
anchor = 'end LeftEdge\n'
for portal in [False, True]:
    name = 'Rule30Submission.lean' if portal else 'Rule30Strikes.lean'
    source = ((S68 if portal else S68/'kit') / name).read_text()
    if portal:
        source = repair(source)
    assert source.count(anchor) == 1
    source = source.replace(anchor, anchor+'\n'+extra+'\n')
    (out/name).write_text(source)
    names = [line.split()[1] for line in source.split('namespace Rule30Strikes\n' if portal else 'namespace Ruliology.CellularAutomata.Rule30Strikes\n', 1)[1].splitlines()
             if line.startswith('theorem ') and not line.startswith('theorem Linked.')]
    prefix = 'Rule30Submission.' if portal else 'Ruliology.CellularAutomata.'
    heads = 'headlines.txt' if portal else 'kit-headlines.txt'
    (out/heads).write_text(''.join(prefix+'Rule30Strikes.'+n+'\n' for n in names))
