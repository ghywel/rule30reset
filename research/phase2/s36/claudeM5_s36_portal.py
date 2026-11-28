"""S36, claudeM5: the portal source for the named western sites, sealed at the verifier's pin 5fb5915.

The pin has the kit's Rule30StripCertificates, Rule30Jen, Rule30PeriodTwo, Rule30FiniteConfigs and Rule30Realization,
and lacks the three kit modules the proof uses. They are carried from the kit, with their text unchanged apart from
these edits:
  * the `module` header, `public import` / `import all` lines and `@[expose] public section` are dropped (one plain
    file);
  * from kit main: Rule30Certificates/FallResidueStrip whole, and from Rule30FallResidues only the definitions `Fall`
    and `Cofinal` with their `open` line, in `Rule30Submission.KitFallResidues` (as in the entry R30-20261128-8c0abe);
  * from the kit branch of that entry (kit pull request #463): Rule30Certificates/FallParityLag whole, for
    `pairAny_of_records`, in `Rule30Submission.FallParities`.
The five modules of this entry follow in build order (WesternPeriodTwo, WesternCalendar, PhysicalCertificateGoldenRank,
PhysicalCertificateGolden, WesternLocalization), with the same edits, their namespace
`Ruliology.CellularAutomata.Rule30WesternPeriodTwo` becoming `Rule30Submission.WesternPeriodTwo` and a line
`open Ruliology.CellularAutomata` after it, so that their `open` lines resolve as in the kit.
Usage: python3 -I claudeM5_s36_portal.py KIT_LEAN_DIR(branch with #463) S34_DIR S36_DIR HEADER.lean OUT.lean
"""
import pathlib, sys

CA = 'Ruliology/CellularAutomata'
PIN_IMPORTS = ['Ruliology.CellularAutomata.Rule30StripCertificates', 'Ruliology.CellularAutomata.Rule30Jen',
               'Ruliology.CellularAutomata.Rule30PeriodTwo', 'Ruliology.CellularAutomata.Rule30FiniteConfigs',
               'Ruliology.CellularAutomata.Rule30Realization']
OWN = [('s34', 'WesternPeriodTwo'), ('s36', 'WesternCalendar'), ('s34', 'PhysicalCertificateGoldenRank'),
       ('s34', 'PhysicalCertificateGolden'), ('s34', 'WesternLocalization')]
KITNS = 'namespace Ruliology.CellularAutomata.Rule30WesternPeriodTwo'

def rename(t):
    t = t.replace('Ruliology.CellularAutomata.Rule30FallResidues', 'Rule30Submission.KitFallResidues')
    t = t.replace('Ruliology.CellularAutomata.Rule30FallParities', 'Rule30Submission.FallParities')
    t = t.replace('open Ruliology.CellularAutomata Rule30StripCertificates Rule30FallResidues',
                  'open Ruliology.CellularAutomata Rule30StripCertificates Rule30Submission.KitFallResidues')
    return t

def plain(path, allowed):
    lines = path.read_text(encoding='utf-8').split('\n')
    assert lines[0] == 'module', path
    for l in lines:
        if l.startswith('public import ') or l.startswith('import '):
            assert l.split()[-1] in allowed, (path, l)
    body = [l for l in lines[1:] if not (l.startswith('public import ') or l.startswith('import '))
            and l != '@[expose] public section']
    return '\n'.join(body).strip('\n')

def own(path, allowed):
    t = plain(path, allowed)
    assert t.count(KITNS + '\n') == 1 and t.count('end Ruliology.CellularAutomata.Rule30WesternPeriodTwo') == 1, path
    t = t.replace(KITNS + '\n', 'namespace Rule30Submission.WesternPeriodTwo\nopen Ruliology.CellularAutomata\n')
    t = t.replace('end Ruliology.CellularAutomata.Rule30WesternPeriodTwo', 'end Rule30Submission.WesternPeriodTwo')
    lines = []
    for l in t.split('\n'):
        if l.startswith('open '):
            words = l.split()
            assert all(w in ('open', 'Rule30Jen', 'Rule30Prize', 'Rule30PeriodTwo', 'Rule30FallResidues',
                             'Rule30FallParities', 'Rule30Realization', 'Ruliology.CellularAutomata') for w in words), l
            l = ' '.join({'Rule30FallResidues': 'Rule30Submission.KitFallResidues',
                          'Rule30FallParities': 'Rule30Submission.FallParities'}.get(w, w) for w in words)
        lines.append(l)
    t = '\n'.join(lines)
    assert 'Rule30FallResidues' not in t and 'Rule30FallParities' not in t, path
    return t

def main():
    kit, s34, s36, header, out = (pathlib.Path(a) for a in sys.argv[1:6])
    lag = 'Ruliology.CellularAutomata.Rule30Certificates.FallParityLag'
    known = set(PIN_IMPORTS) | {'Ruliology.CellularAutomata.Rule30Certificates.FallResidueStrip',
                                'Ruliology.CellularAutomata.Rule30FallResidues', lag} | {n for _, n in OWN}
    parts = [''.join(f'import {i}\n' for i in PIN_IMPORTS), '\n', header.read_text(encoding='utf-8').rstrip('\n'), '\n']
    strip = plain(kit / CA / 'Rule30Certificates/FallResidueStrip.lean', set(PIN_IMPORTS))
    parts.append(f'\n/-! ## Carried from the kit at main: Rule30Certificates.FallResidueStrip -/\n\n{rename(strip)}\n')
    full = (kit / CA / 'Rule30FallResidues.lean').read_text(encoding='utf-8')
    start = full.index('open Ruliology.CellularAutomata.Rule30Jen\n\ndef Fall (i : Int)')
    stop = full.index('private theorem escape', start)
    defs = full[start:stop].strip('\n')
    assert defs.count('def ') == 2 and 'def Fall' in defs and 'def Cofinal' in defs, defs
    parts.append('\n/-! ## Carried from the kit at main: Fall and Cofinal, from Rule30FallResidues -/\n\n'
                 f'namespace Rule30Submission.KitFallResidues\n\n{defs}\n\nend Rule30Submission.KitFallResidues\n')
    parts.append('\n/-! ## Carried from the kit pull request of the entry R30-20261128-8c0abe: '
                 f'Rule30Certificates.FallParityLag -/\n\n'
                 f'{rename(plain(kit / CA / "Rule30Certificates/FallParityLag.lean", known))}\n')
    for where, name in OWN:
        src = (s34 if where == 's34' else s36) / f'{name}.lean'
        parts.append(f'\n/-! ## {name} -/\n\n{own(src, known)}\n')
    text = ''.join(parts)
    assert '"' not in text and '\\' not in text and '#print' not in text and 'import Std' not in text
    assert 'Ruliology.CellularAutomata.Rule30Fall' not in text and 'Ruliology.CellularAutomata.Rule30Western' not in text
    out.write_bytes(text.encode('utf-8'))
    print(out, len(text.encode('utf-8')), 'bytes,', text.count('\n'), 'lines')

if __name__ == '__main__':
    main()
