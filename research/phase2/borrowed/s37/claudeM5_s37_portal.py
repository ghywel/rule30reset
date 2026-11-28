"""K92.5.B, claudeM5: the portal source for the seven-spaced single-spike entry, sealed at the verifier's pin 5fb5915.

The pin lacks the four kit modules the proof builds on, which reached the kit later (main 6289b3b):
  Rule30Certificates/PeriodTwoMass, Rule30PeriodTwoMass, Rule30Certificates/MassCounterexamples and
  Rule30MassCounterexamples. They are carried whole from kit main, in build order, with their text unchanged apart
  from these edits:
  * the `module` header, the `public import` lines and `@[expose] public section` are dropped (one plain file);
  * `Ruliology.CellularAutomata.Rule30MassCounterexamples` becomes `Rule30Submission.Rule30MassCounterexamples`, and
    `Ruliology.CellularAutomata.Rule30PeriodTwoMass` becomes `Rule30Submission.Rule30PeriodTwoMass`;
  * Rule30PeriodTwoMass opens `namespace Ruliology.CellularAutomata` / `namespace Rule30PeriodTwoMass`; the outer
    namespace becomes `Rule30Submission`, and `open Ruliology.CellularAutomata` is added before its first `open`, so
    that its kit names (Rule30Jen, Rule30Prize, Rule30PeriodTwo, Rule30ZeroBoundary) resolve as before. The same
    `open` line is added at the top of Rule30Certificates/PeriodTwoMass, for the same reason.
Every other module these import is at the pin; Rule30ZeroBoundary is hoisted as the one import. Its pin revision
lacks seven lemmas added on main later, none of which the carried modules or the proof use.
The proof's eight modules follow in build order (the seven research modules, then the two-scale corollary), each
with its `module` header, import lines and `@[expose] public section` dropped and its body placed inside
`namespace Rule30Submission`, as the S32 entry's assembler did. Their own namespaces (SevenSpacedCutoffs, ...) thus
become `Rule30Submission.SevenSpacedCutoffs`, and so on. The `import all` lines gave access to private lemmas; in one
file that access is automatic.
SevenSpacedCutoffs and SevenSpikeGCertificates are taken from S37_DIR, where claudeM5_s37_shallow.py has re-cut the
offset-17 tape into 2,048 segments of 3,584 ticks (the same tape) and moved added_literal_failure after it, so that
LeanLink's in-process kernel check does not overflow its stack.
Usage: python3 -I claudeM5_s37_portal.py KIT_LEAN_DIR(at main) RESEARCH_DIR S37_DIR HEADER.lean OUT.lean
"""
import pathlib, sys

CA = 'Ruliology/CellularAutomata'
PIN_IMPORTS = ['Ruliology.CellularAutomata.Rule30ZeroBoundary']
KIT = ['Rule30Certificates/PeriodTwoMass', 'Rule30PeriodTwoMass', 'Rule30Certificates/MassCounterexamples',
       'Rule30MassCounterexamples']
RESEARCH = ['SevenSpacedCutoffs', 'SevenSpikeWindows', 'SevenSpikeMassUpper', 'SevenSpikeGReplay',
            'SevenSpikeGCertificates', 'SevenSpikeEven', 'SevenSpacedExcess']
NEW = ['SevenSpikeTwoScales']
RECUT = {'SevenSpacedCutoffs', 'SevenSpikeGCertificates'}  # made shallow by s37/claudeM5_s37_shallow.py
KNOWN = set(PIN_IMPORTS) | {'Ruliology.CellularAutomata.' + m.replace('/', '.') for m in KIT} | set(RESEARCH)


def rename(t):
    t = t.replace('Ruliology.CellularAutomata.Rule30MassCounterexamples', 'Rule30Submission.Rule30MassCounterexamples')
    t = t.replace('Ruliology.CellularAutomata.Rule30PeriodTwoMass', 'Rule30Submission.Rule30PeriodTwoMass')
    return t


def plain(path, allowed):
    lines = path.read_text(encoding='utf-8').split('\n')
    assert lines[0] == 'module', path
    body = []
    for l in lines[1:]:
        if l.startswith(('public import ', 'import all ', 'import ')):
            assert l.split()[-1] in allowed, (path, l)
            continue
        if l == '@[expose] public section':
            continue
        body.append(l)
    return '\n'.join(body).strip('\n')


def one(text, old, new):
    assert text.count(old) == 1, (old, text.count(old))
    return text.replace(old, new)


def main():
    kit, research, s37, header, out = (pathlib.Path(a) for a in sys.argv[1:6])
    parts = [''.join(f'import {i}\n' for i in PIN_IMPORTS), '\n', header.read_text(encoding='utf-8').rstrip('\n'), '\n']
    for m in KIT:
        text = plain(kit / CA / (m + '.lean'), KNOWN)
        if m == 'Rule30PeriodTwoMass':
            text = one(text, 'namespace Ruliology.CellularAutomata\nnamespace Rule30PeriodTwoMass\n',
                       'namespace Rule30Submission\nnamespace Rule30PeriodTwoMass\n')
            text = one(text, '\nopen Rule30Jen Rule30Prize Rule30PeriodTwo\n',
                       '\nopen Ruliology.CellularAutomata\nopen Rule30Jen Rule30Prize Rule30PeriodTwo\n')
            text = one(text, 'end Rule30PeriodTwoMass\nend Ruliology.CellularAutomata',
                       'end Rule30PeriodTwoMass\nend Rule30Submission')
        text = rename(text)
        if m == 'Rule30Certificates/PeriodTwoMass':
            text = one(text, 'namespace Rule30Submission.Rule30PeriodTwoMass\n',
                       'namespace Rule30Submission.Rule30PeriodTwoMass\n\nopen Ruliology.CellularAutomata\n')
        parts.append(f'\n/-! ## Carried from the kit at main: {m.replace("/", ".")} -/\n\n{text}\n')
    parts.append('\nnamespace Rule30Submission\n')
    for name in RESEARCH + NEW:
        src = (s37 if name in NEW or name in RECUT else research) / f'{name}.lean'
        parts.append(f'\n/-! ## {name} -/\n\n{rename(plain(src, KNOWN))}\n')
    parts.append('\nend Rule30Submission\n')
    text = ''.join(parts)
    assert '"' not in text and '\\' not in text and '#print' not in text and 'import Std' not in text
    assert 'Ruliology.CellularAutomata.Rule30MassCounterexamples' not in text
    assert 'Ruliology.CellularAutomata.Rule30PeriodTwoMass' not in text
    out.write_bytes(text.encode('utf-8'))
    print(out.name, len(text.encode('utf-8')), 'bytes,', text.count('\n'), 'lines')


if __name__ == '__main__':
    main()
