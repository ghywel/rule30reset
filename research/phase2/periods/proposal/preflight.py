"""Build a single-source proposal for the pinned verifier. No network or publishing."""
from pathlib import Path
import argparse
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
KIT = ROOT / 'Rule30PrizeKit'
REV = '336d66114571fa6b632eda7832428969a6b67769'
PIN = '5fb591588cfa869bfdc47946799b5ddd70a903d1'
BASE = 'Ruliology.CellularAutomata.'
# Inclusive source ranges. Keep upstream declaration bodies verbatim. Omit
# unrelated theorems (notably the translated black/white period exclusions).
CARRY = {
    'Rule30PulseRelay': [(21,278),(337,337)],
    'Rule30FivePairRelay': [(29,36),(48,59),(149,297),(394,394)],
    'Rule30Certificates/WallPotential': [(5,None)],
    'Rule30WallPotential': [(26,191),(218,222),(436,436)],
}
IMPORTS = ['Rule30Prize','Rule30FiniteBlackRuns','Rule30FastImage','Rule30FiniteStrips']
LOCAL = ['SparseSpan.lean','ThreeWhites.lean','SparsePhase.lean']


def body(raw):
    return '\n'.join(line for line in raw.splitlines()
                     if not line.startswith(('module','public import ','import ',
                                             '@[expose] public section'))).strip()


def carried(name):
    path = 'lean/Ruliology/CellularAutomata/'+name+'.lean'
    raw = subprocess.check_output(['git','-C',KIT,'show',f'{REV}:{path}']).decode()
    lines = raw.splitlines(keepends=True)
    parts = [''.join(lines[a-1:b]) for a,b in CARRY[name]]
    return f'-- {name} at {REV}\n'+body('\n'.join(parts))


def generate():
    parts = ['import '+BASE+name for name in IMPORTS]
    parts += ['','namespace Rule30Submission','open Ruliology.CellularAutomata','']
    for name in CARRY:
        parts += ['section',carried(name),'end','']
    parts += ['open Ruliology.CellularAutomata','']
    for name in LOCAL:
        path = (HERE.parent if name == 'ThreeWhites.lean' else HERE) / name
        text = body(path.read_text())
        parts += ['section',text.replace('namespace '+BASE,'namespace ').replace(
            'end '+BASE,'end '),'end','']
    parts += ['end Rule30Submission','']
    source = '\n'.join(parts)
    if '"' in source or chr(92) in source:
        raise ValueError('Notebook string requires escaping')
    return source


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('out', type=Path)
    out=p.parse_args().out.resolve()
    if out.is_relative_to(ROOT):
        raise ValueError('Use a fresh directory outside this repository')
    source=generate()
    out.mkdir(parents=True,exist_ok=False)
    (out/'Rule30Submission.lean').write_text(source)
    (out/'headlines.txt').write_bytes((HERE/'headlines.txt').read_bytes())
