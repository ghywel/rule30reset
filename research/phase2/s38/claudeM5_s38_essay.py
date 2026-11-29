"""claudeM5: fill the essay draft's placeholders for the portal packet.
{AUTHORS} from authors.txt, {ABSTRACT} from abstract.txt (one line), and {LEAN_IMPORT_CELL} with the LeanLink import
of Rule30Submission.lean, verbatim, as in the earlier packets.
Usage: python3 -I claudeM5_s38_essay.py DRAFT.md PACKET_DIR
"""
import pathlib, sys
draft, packet = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
t = draft.read_text(encoding='utf-8')
authors = (packet / 'authors.txt').read_text(encoding='utf-8').strip()
abstract = (packet / 'abstract.txt').read_text(encoding='utf-8').strip()
source = (packet / 'Rule30Submission.lean').read_text(encoding='utf-8')
assert '\n' not in abstract and '"' not in source and '\\' not in source
cell = ('```wl\nrule30Submission = LeanImportString[(*Iconize["Lean source"]*)"' + source +
        '", "ProjectDir" -> $Rule30PrizeKit]\n```')
for key, val in (('{AUTHORS}', authors), ('{ABSTRACT}', abstract), ('{LEAN_IMPORT_CELL}', cell)):
    assert t.count(key) == 1, key
    t = t.replace(key, val)
(packet / 'essay.md').write_text(t, encoding='utf-8')
print(packet / 'essay.md', len(t.encode('utf-8')), 'bytes')
