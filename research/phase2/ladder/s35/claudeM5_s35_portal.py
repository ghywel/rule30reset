"""K92.2, claudeM5: the portal source for the outer-cover entry, sealed at the verifier's kit pin 5fb5915.

The source imports only the pin's Rule30ZeroBoundary. Two kinds of text follow it.

1. Rule30LateTwins, carried whole from kit main 6289b3b (it is not at the pin; it imports only Rule30ZeroBoundary).
   Edits, and only these:
     * the `module` header, the `public import` line and `@[expose] public section` are dropped (one plain file);
     * `namespace Ruliology.CellularAutomata.Rule30LateTwins` becomes `namespace Rule30Submission.KitLateTwins`,
       and its `end Rule30LateTwins` becomes `end Rule30Submission.KitLateTwins`;
     * its `open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm` gains a leading `Ruliology.CellularAutomata`,
       because the carried namespace no longer sits under `Ruliology.CellularAutomata`.
2. The four research modules (BlockCover, StaggeredCover, DrivenTen, DrivenShell), in build order inside
   `namespace Rule30Submission`, with their `import` lines dropped and these edits:
     * the namespace prefix `PhaseTwo.` is dropped (`Rule30Submission.BlockCover`, `.DrivenTen`, `.DrivenShell`);
     * `Rule30LateTwins` in their `open` lines becomes `KitLateTwins`;
     * BlockCover is reduced to its two definitions, `OneBlock` and `leading`; its other theorems are not used;
     * DrivenTen loses the eight-tick certificate (`eight_checks`, `ten_driven`, `one_block`, `outer_cover`), which
       the ten-tick certificate supersedes; the kit version keeps it.
Usage: python3 -I claudeM5_s35_portal.py LATETWINS.lean(at main) LADDER_DIR HEADER.lean OUT.lean
"""
import pathlib, sys

def plain_kit(text):
    lines = text.split('\n')
    assert lines[0] == 'module'
    imports = [l for l in lines if l.startswith('public import ') or l.startswith('import ')]
    assert imports == ['public import Ruliology.CellularAutomata.Rule30ZeroBoundary'], imports
    body = [l for l in lines[1:] if l not in imports and l != '@[expose] public section']
    t = '\n'.join(body).strip('\n')
    for old, new in [('namespace Ruliology.CellularAutomata.Rule30LateTwins\n', 'namespace Rule30Submission.KitLateTwins\n'),
                     ('\nend Rule30LateTwins', '\nend Rule30Submission.KitLateTwins'),
                     ('open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm\n',
                      'open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm\n')]:
        assert t.count(old) == 1, old
        t = t.replace(old, new)
    assert 'Ruliology.CellularAutomata.Rule30LateTwins' not in t
    return t

def research(path, expect_import):
    lines = path.read_text(encoding='utf-8').split('\n')
    imports = [l for l in lines if l.startswith('import ')]
    assert imports == [f'import {expect_import}'], (path, imports)
    t = '\n'.join(l for l in lines if not l.startswith('import ')).strip('\n')
    t = t.replace('PhaseTwo.', '')
    t = t.replace(' Rule30LateTwins\n', ' KitLateTwins\n')
    assert 'PhaseTwo' not in t and 'Rule30LateTwins' not in t, path
    return t

def cut(t, start, stop):
    """Remove t[start:stop], both markers given as unique substrings; stop is kept."""
    i, j = t.index(start), t.index(stop)
    assert t.count(start) == 1 and t.count(stop) == 1 and i < j
    return t[:i] + t[j:]

def main():
    late, ladder, header, out = (pathlib.Path(a) for a in sys.argv[1:5])
    kit = plain_kit(late.read_text(encoding='utf-8'))
    block = research(ladder / 'BlockCover.lean', 'Ruliology.CellularAutomata.Rule30LateTwins')
    one = block[block.index('/-- With the exterior word fixed'):block.index('private theorem flat_length')]
    lead = block[block.index('/-- The leading packed word'):block.index('private theorem width_at')]
    head = block[:block.index('/-- With the exterior word fixed')]
    block = head + one + lead + 'end BlockCover'
    assert block.count('def ') == 2 and 'theorem' not in block
    stag = research(ladder / 'StaggeredCover.lean', 'BlockCover')
    ten = research(ladder / 'DrivenTen.lean', 'StaggeredCover')
    ten = cut(ten, 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem eight_checks',
              'theorem cover_of_check')
    ten = cut(ten, 'theorem one_block', 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem ten_checks')
    ten = ten.replace('/-! Ten moving-edge cells contract under eight arbitrary ticks of a common\ntwo-cell driver.',
                      '/-! Ten moving-edge cells contract under ten arbitrary ticks of a common\ntwo-cell driver.')
    ten = ten.replace('The finite checker stops a branch as soon as its image fits in 27 words. -/',
                      'The finite checker stops a branch as soon as its image fits in 23 words. -/')
    for gone in ['eight_checks', 'ten_driven', 'one_block', 'theorem outer_cover']:
        assert gone not in ten, gone
    shell = research(ladder / 'DrivenShell.lean', 'DrivenTen')
    parts = ['import Ruliology.CellularAutomata.Rule30ZeroBoundary\n\n',
             header.read_text(encoding='utf-8').rstrip('\n') + '\n',
             f'\n/-! ## Carried from the kit at main: Rule30LateTwins -/\n\n{kit}\n',
             '\nnamespace Rule30Submission\n']
    for name, text in [('BlockCover', block), ('StaggeredCover', stag), ('DrivenTen', ten), ('DrivenShell', shell)]:
        parts.append(f'\n/-! ## {name} -/\n\n{text}\n')
    parts.append('\nend Rule30Submission\n')
    text = ''.join(parts)
    assert '"' not in text and '\\' not in text and '#print' not in text and 'import Std' not in text
    out.write_bytes(text.encode('utf-8'))
    print(out, len(text.encode('utf-8')), 'bytes,', text.count('\n'), 'lines')

if __name__ == '__main__':
    main()
