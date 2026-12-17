"""Recreate the two S47 single-source tests. Private build input, no publishing.

python3 -I preflight.py OUT [--original]
Requires the kit sources in the local git clone, including ba41cd1.
The original run reads the local proofs from bef2bb9. The revised run
takes them from the current checkout. All output goes outside the repo.
"""
import argparse
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
LOCAL = HERE.parent
ROOT = LOCAL.parents[3]
KIT = ROOT / 'Rule30PrizeKit'
KIT_SRC = 'lean/Ruliology/CellularAutomata/'
KIT_REF = 'ba41cd1'
OLD_REF = 'bef2bb9'

LATE = ['Rule30HorizontalWords', 'Rule30Certificates/HorizontalDiversityFive',
        'Rule30HorizontalDiversityBounds', 'Rule30TerminalCensus',
        'Rule30DrivenLeftComplexity', 'Rule30LateForks']
UNIFORM = ['Rule30Certificates/TrappedRunMasks', 'Rule30Certificates/AlternatingArrivals',
           'Rule30SourceArrivals', 'Rule30AlternatingArrivals', 'Rule30UniformEntry']
BOTH = ('Boundary Runs Recurrent Stripe ShieldWord Visibility Continuation Families '
        'Code Rhythm GapBudget GapTransfer').split()
SEED = ['RecurrentSeed', 'SeedFamilies', 'SeedBudget']
HEADLINES = {
    'Visibility': 'visible_iff forever stripe_visible',
    'SeedFamilies': 'problem1_of_black problem1_of_visible problem1_of_batches hidden_in_every_phase',
    'Recurrent': 'recurrent_residue',
    'Stripe': 'read_next prescribe read_visible three_bits code_repeats',
    'SeedBudget': 'no_alternation',
}
EXTRA = {
    'Recurrent': 'small_iff_tail_period',
    'SeedLimits': 'recurring_siblings one_arrival_phase',
    'CodeClock': 'least_period half_rate lower',
}


def git_file(repo, rev, path):
    return subprocess.check_output(['git', '-C', repo, 'show', f'{rev}:{path}']).decode()


def make(out, original):
    modules = (LATE if original else []) + UNIFORM
    local = BOTH + ([] if original else ['Limits', 'TailCover']) + SEED
    if not original:
        local += ['SeedLimits', 'CodeClock', 'ShortPeriods']
    imports, parts = set(), []
    for kit, names in [(True, modules), (False, local)]:
        if kit and not original:
            parts.append('namespace Rule30Submission.Carried\nopen Ruliology.CellularAutomata')
        if not kit:
            if original:
                parts.append('namespace Rule30Submission')
            else:
                parts.append('end Rule30Submission.Carried')
                parts.append('namespace Rule30Submission\nopen Carried.Ruliology.CellularAutomata')
        for name in names:
            path = LOCAL / (name + '.lean')
            if kit:
                text = git_file(KIT, KIT_REF, KIT_SRC + name + '.lean')
            elif original:
                text = git_file(ROOT, OLD_REF, path.relative_to(ROOT))
            else:
                text = path.read_text()
            body = []
            for line in text.splitlines():
                if line.strip() in ('module', '@[expose] public section'):
                    continue
                match = re.match(r'^(?:(?:public|meta) )*import (\S+)', line)
                if match:
                    mod = match[1]
                    if mod.startswith(('Lean.', 'Ruliology.')):
                        if mod.split('CellularAutomata.')[-1].replace('.', '/') not in modules:
                            imports.add(mod)
                    elif mod != 'Init' and mod not in local:
                        raise ValueError('Unaccounted import ' + mod)
                    continue
                body.append(line)
            parts.append('section\n' + '\n'.join(body).strip() + '\nend')
    parts.append('end Rule30Submission')
    start = '\n'.join('import ' + m for m in sorted(imports))
    source = start + '\n\n' + '\n\n'.join(parts) + '\n'
    groups = [HEADLINES] if original else [HEADLINES, EXTRA]
    names = [f'Rule30Submission.SplitForecast.{ns}.{n}'
             for group in groups for ns, nms in group.items() for n in nms.split()]
    if not original:
        if names != (HERE / 'headlines.txt').read_text().splitlines():
            raise ValueError('Revised names differ from the proposal')
        if '"' in source or chr(92) in source:
            raise ValueError('Revised Lean needs escaping in the notebook')
    out = out.resolve()
    if out.is_relative_to(ROOT):
        raise ValueError('Use a fresh output directory outside the project')
    out.mkdir(parents=True, exist_ok=False)
    (out / 'Rule30Submission.lean').write_text(source)
    (out / 'headlines.txt').write_text(''.join(n + '\n' for n in names))
    print(len(modules), 'carried kit modules,', len(local), 'local files,', len(names), 'headlines')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('--original', action='store_true')
    args = parser.parse_args()
    make(args.out, args.original)
