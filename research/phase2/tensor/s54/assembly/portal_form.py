"""Build a compatibility preview from the kit git objects. No network or posting."""
import subprocess
import sys
from pathlib import Path

src = Path(__file__).resolve().parent
main = '89a5cce47c98980d9b0cf29176bb81c6856790dd'


def read(tag, name):
    path = 'lean/Ruliology/CellularAutomata/Rule30' + name + '.lean'
    return subprocess.check_output(['git', '-C', sys.argv[1], 'show', tag + ':' + path],
                                   text=True).splitlines()


def include(name, author, first, last):
    lines = read(main, name)
    print(f'\n/- Rule30{name} ({author}), kit {main[:7]}, lines {first}–{last}. -/')
    print('\n'.join(lines[first-1:last]).replace('namespace Ruliology.CellularAutomata.',
                                               'namespace Rule30Submission.'))
    print('end Rule30Submission.Rule30' + name)


print('''import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30FourFronts

/-! Quiet stretches beside 0111. The following three kit excerpts supply
the driven step, moving-edge deadline and single-seed clock missing from the pin.
New arguments begin in Rule30Submission.Rule30Quiet.

After Russell Foltz-Smith's Rule 30 research map (un1crom.github.io/rule30) and
David L. Condrey's study of the 0111 wall (dcondrey/rule30). -/
open Ruliology.CellularAutomata''')
include('GateTrapBranching', 'Tigran Nersissian with ChatGPT and Claude', 17, 38)
include('EdgeLocation', 'Trevor Cappallo and OpenAI Codex', 24, 237)
# The original five band computations exceed the smaller replay stack.
# Split the same run into chunks. Every Python intermediate is proved
# equal to its Lean evolution before it can be used as a checkpoint.
seed = read(main, 'SeedLeftSide')
print('/- Rule30SeedLeftSide (G.P.J.W. Quint), kit 89a5cce, lines 24-57 and 92-251.')
print('The proof of seed_band uses shorter checked intervals. -/')
print('\n'.join(seed[23:57]).replace('namespace Ruliology.CellularAutomata.',
                                   'namespace Rule30Submission.'))
v = 1
prev = '1'
start = 0
steps = []
while start < 77920:
    n = min(3200, 77920-start)
    end = start+n
    for _ in range(n):
        v = ((v << 2) ^ ((v << 1) | v)) % (1 << 58289)
    new = f'band{end}'
    if end < 77920:
        print(f'private def {new} : Nat := {hex(v)}')
    else:
        new = 'A0 % 2 ^ 58289'
    print(f'private theorem gap{end} : rowAt 58289 {prev} {n} = {new} := by')
    print(f'  rw [← bandRun_eq 58289 {n.bit_length()} {n} {prev} (by decide)]')
    print('  decide +kernel')
    steps.append((n, end))
    prev, start = new, end
print('\n'.join(seed[91:93]))
ticks = ' + '.join(str(n) for n, _ in steps)
print(f'  rw [show (77920 : Nat) = {ticks} from rfl,')
print("    " + ", ".join(["rowAt_add'"]*(len(steps)-1)) + ",")
print("    " + ", ".join('gap'+str(end) for _, end in steps) + "]")
print('\n'.join(seed[95:251]))
print('end Rule30Submission.Rule30SeedLeftSide')
body = (src / 'Full.lean').read_text().split('@[expose] public section', 1)[1]
print(body.replace('Ruliology.CellularAutomata.Rule30Quiet', 'Rule30Submission.Rule30Quiet').rstrip())
