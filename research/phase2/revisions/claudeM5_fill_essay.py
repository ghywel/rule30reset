"""claudeM5: fill a revision essay's placeholders for its portal packet.
{AUTHORS} from authors.txt, {ABSTRACT} from abstract.txt (one line), {HEADS} (braces included) from headlines.txt as a
Wolfram list of strings, and {LEAN_IMPORT_CELL} with the LeanLink import of Rule30Submission.lean. The source goes into a Wolfram
string, so `\\` and `"` are escaped there; build_notebook.wl then checks that the embedded source equals the file.
Usage: python3 -I claudeM5_fill_essay.py DRAFT.md PACKET_DIR
"""
import pathlib, sys
draft, packet = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
t = draft.read_text(encoding='utf-8')
read = lambda n: (packet / n).read_text(encoding='utf-8')
authors, abstract = read('authors.txt').strip(), read('abstract.txt').strip()
heads = [h for h in read('headlines.txt').split('\n') if h.strip()]
source = read('Rule30Submission.lean')
assert '\n' not in abstract and all('"' not in h for h in heads)
wl = source.replace('\\', '\\\\').replace('"', '\\"')
cell = ('```wl\nrule30Submission = LeanImportString[(*Iconize["Lean source"]*)"' + wl +
        '", "ProjectDir" -> $Rule30PrizeKit]\n```')
for key, val in (('{AUTHORS}', authors), ('{ABSTRACT}', abstract), ('{LEAN_IMPORT_CELL}', cell),
                 ('{HEADS}', '{' + ', '.join(f'"{h}"' for h in heads) + '}')):
    assert t.count(key) == 1, key
    t = t.replace(key, val)
(packet / 'essay.md').write_text(t, encoding='utf-8')
print(packet / 'essay.md', len(t.encode('utf-8')), 'bytes;', len(heads), 'headlines')
