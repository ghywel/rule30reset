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
