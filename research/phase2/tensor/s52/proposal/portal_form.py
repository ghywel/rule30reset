"""Emit the standalone proof for the portal verifier pin, Lean 4.35.0.

Call with a checkout at 5193a04 for the three PulseRelay declarations
and an output path. The verifier predates PulseRelay and ForcingWords.
"""
import hashlib
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent


def build(kit):
    assert subprocess.check_output(['git', '-C', str(kit), 'rev-parse', 'HEAD'],
                                   text=True).strip() == '5193a04f6c356a346399439c300263ffdd617cb6'
    with ZipFile(HERE.parents[1]/'s50/S50-packet-b.zip') as z:
        previous = z.read('S50-packet-b/packet/Rule30Submission.lean').decode()
    assert hashlib.sha256(previous.encode()).hexdigest() == 'cf707e47585036f5c3c0a51a2d03d6fa2316ba59258896962539adecdd8fc44e'
    relay = subprocess.check_output(['git', '-C', str(kit), 'show',
        'HEAD:lean/Ruliology/CellularAutomata/Rule30PulseRelay.lean'], text=True)

    def lines(start, n):
        return '\n'.join(relay[relay.index(start):].splitlines()[:n])

    imports = 'import Ruliology.CellularAutomata.Rule30WhitePulse\n'
    part = """
/- The interface for simultaneous wall building from the catalogue module
Rule30PulseRelay. The nine-tick bound invokes Rule30FiniteBlackRuns. -/
namespace Rule30Submission.Rule30PulseRelay
open Rule30Realization
namespace EchoGeometry
""" + lines('def WBAt ',3) + """
end EchoGeometry
open EchoGeometry
""" + lines('def Builds ',2) + '\n' + lines('theorem nineBuilds ',1) + """
end Rule30Submission.Rule30PulseRelay

"""
    src = (HERE/'Rule30SharpPrefix.lean').read_text()
    src = src[src.index('/-!'):]
    # Prior to PulseRelay.exact_first_relay the same seven-tick witness
    # can be checked directly by kernel reduction.
    old = (HERE.parents[1]/'shortest/Deadline.lean').read_text()
    seven = old[old.index('private def sevenRow'):old.index('private theorem eight')]
    src = src[:src.index('/-- The sharp first relay')] + seven + src[src.index('private theorem eight'):]
    for a,b in [
        ('@[expose] public section',''),
        ('namespace Ruliology.CellularAutomata.Rule30SharpPrefix','namespace Rule30Submission.Rule30SharpPrefix'),
        ('end Ruliology.CellularAutomata.Rule30SharpPrefix','end Rule30Submission.Rule30SharpPrefix'),
        ('open Rule30EasternRuns (Patch)\n',''),
        ('Rule30WesternReferences.Stripe.shield (x:=evol x) (fun _ _ => rfl)', 'Rule30ForcingWords.shield x'),
    ]:
        assert src.count(a)==1, a
        src=src.replace(a,b)
    out = imports + previous + part + src
    assert '"' not in out and chr(92) not in out
    return out


if __name__ == '__main__':
    result = build(Path(sys.argv[1]))
    Path(sys.argv[2]).write_text(result)
    print('Portal bytes',len(result.encode()),hashlib.sha256(result.encode()).hexdigest())
