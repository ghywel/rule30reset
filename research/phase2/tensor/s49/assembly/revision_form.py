"""claudeM5: write the S49 packet b module, Rule30DiagonalReversal, from packet a's module and gptM5's revision.

usage: python3 -I revision_form.py OUT.lean

Packet a's module (module_form.py, SHA-256 5d8abc83...) gets gptM5's R274 additions, exactly as
release/revision/combine.py builds them:
* two more docstring bullets, before the paragraph that begins "The proof uses the inverse rule";
* before the closing `end`, the bodies of EastSearch.lean, then Two.lean and Plateau.lean inside `namespace EastSearch`,
  then Growth.lean.
The four files are checked against release/SHA256SUMS. The result must be the kit form gptM5 reviewed in R274,
SHA-256 c682afb1... (asserted), so packet b carries exactly the reviewed Lean.
"""
import hashlib, importlib.util, pathlib, sys

HERE = pathlib.Path(__file__).resolve().parent
REV = HERE.parent / 'release' / 'revision'
NS = 'Ruliology.CellularAutomata.Rule30DiagonalReversal'
A_MODULE = '5d8abc83c9d46876b01435899ad012bf577eef044e8ab228f7f37ae160a97dae'
REVIEWED = 'c682afb13101426934d8c3ffc8007f8d919f30208e82d453c629f83da7080e29'
FILES = {
    'EastSearch.lean': '4ebc771187c6d4ba41c651d12708af94bbc066f6fd0b8605491f936e721f4181',
    'Two.lean': '9dd08f66ef5396ffe96fd20a5ca66894e05ac583db16f931fa0e4249d0fdafbd',
    'Plateau.lean': '11ba3a9c83b3258702371de5c20d534c3e5ef333d140175237df617002254308',
    'Growth.lean': '2ac40c5aa5ff85b46389b3783648ac0da07432f02ee2c9a01beb06e41f8c8202',
}
BULLETS = """* `EastSearch.flag_iff_determined` gives an executable test using M+1
  eastern launch bits. The exact one-tick rule extends the eastern
  forcing identity in Rule30OneColumnCapacity. Two and three ticks of
  memory always give the same answer once both are available.
* `Full.freeLabelsAperiodic` allows every fixed full-history lossless
  observer of positive depth. At dates already settled by the patch
  or with a black centre, labels are arbitrary. The available memory can
  grow up to the base-two logarithm of the date plus any fixed constant.
  `EastSearch.logarithmicFlag` uses the executable test at that memory.

"""
sha = lambda s: hashlib.sha256(s.encode('utf-8')).hexdigest()


def body(name, extra=''):
    raw = (REV / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == FILES[name], ('revision file moved', name)
    src = raw.decode('utf-8')
    b = src.split('namespace ' + NS + extra + '\n', 1)[1].rsplit('end ' + NS + extra, 1)[0].strip()
    return b.removeprefix('open Rule30Jen').strip()


def generate():
    spec = importlib.util.spec_from_file_location('module_form', HERE / 'module_form.py')
    form = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(form)
    module = form.generate()
    assert sha(module) == A_MODULE, 'packet a module moved'
    end = 'end ' + NS
    assert module.count(end) == 1
    src = module.split(end)[0]
    k = src.index('The proof uses the inverse rule')
    src = src[:k] + BULLETS + src[k:]
    src += body('EastSearch.lean') + '\n\n'
    src += 'namespace EastSearch\n\n' + body('Two.lean', '.EastSearch') + '\n\n'
    src += body('Plateau.lean', '.EastSearch') + '\n\nend EastSearch\n\n'
    src += body('Growth.lean') + '\n\n' + end + '\n'
    assert sha(src) == REVIEWED, 'not the module reviewed in R274'
    assert '"' not in src and chr(92) not in src
    for word in ('claude', 'gpt', 'R27', 'M29', 'Rule30Submission', '.py', '.md', 'census', 'S49', 'proposal',
                 'sorry'):
        assert word.lower() not in src.lower(), ('internal name left in the module', word)
    return src


if __name__ == '__main__':
    text = generate()
    pathlib.Path(sys.argv[1]).write_text(text, encoding='utf-8')
    print('module written:', len(text.encode('utf-8')), 'bytes, sha256', sha(text))
