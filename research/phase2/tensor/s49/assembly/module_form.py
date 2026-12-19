"""claudeM5: write the S49 Lean module, Rule30DiagonalReversal, from its three checked sources.

usage: python3 -I module_form.py OUT.lean

* gptM5's proposed kit module (R271, proposal/Rule30DiagonalReversal.lean, as listed in proposal/SHA256SUMS). Its
  first line through the last line before the module docstring's closing paragraph is kept byte for byte, and so is
  everything from `@[expose] public section` to the line before the closing `end`.
* Two bullets are added to the module docstring, for the parts below.
* Before the closing `end`, claudeM5's research block (review/Omission.lean, M297): the largest omission rule. The
  supplement's module header, imports, namespace and `open` are dropped; it used `import all` only to reach the
  module's private lemmas, which are now in the same file.
* Then gptM5's checked supplement proposal/FullTest.lean, in `namespace Full`, without its own copy of `Orbit`,
  which the research block now defines with the same body.
Removing the two bullets and the two appended sections gives R271's file back byte for byte (asserted below).
"""
import hashlib, pathlib, sys

HERE = pathlib.Path(__file__).resolve().parent
TENSOR = HERE.parent.parent
PROPOSAL = TENSOR / 'proposal'
REVIEW = TENSOR / 'review'
NS = 'Ruliology.CellularAutomata.Rule30DiagonalReversal'
SHA = {
    PROPOSAL / 'Rule30DiagonalReversal.lean': 'f91d79727e209f8aed70aaceb981eb1cd98fdd6d1cd2519ac08ca2faab186632',
    PROPOSAL / 'FullTest.lean': '4f6566e0fe3ebef65b9d76a3f80a4d27f52c147b44a84306fd20ac235c8fab0b',
    REVIEW / 'Omission.lean': '5636cc84c0a798d142c718a2e24781c5e6c605ca204348a8ab7bdf6298bed20d',
}


def read(path):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA[path], ('source moved', path.name)
    return raw.decode('utf-8')


ANCHOR = '\nThe proof uses the inverse rule and moving left edge from Rule30Jen,'
BULLETS = """* For full histories, `Full.lossless_iff_test` is the window test for a fixed
  observer. `decodeDetermined` omits every white reading that the recovered cells
  already fix among full histories (`Determined`). By `determined_iff_eastFixed` this
  happens exactly when the centre and the eastern bits recovered on earlier white dates
  fix the eastern bit. `whiteRepeat` is the case of memory one.
* `omittedAperiodic`: any omission rule that decides from a bounded patch of recovered
  cells, and fires only where that patch fixes the next western bit, keeps every fixed
  self-dual report aperiodic under an eventually periodic centre. This covers the
  largest rule at every memory (`determinedAperiodic`) and the computable memory-one
  rule (`repeatAperiodic`).
"""
FULL_DOC = """/-! ## Fixed observers of full histories

The companion of `decodes_iff_localTest` when the eastern half also evolves. The test
only uses records of full evolutions in a common centre and west-prefix class.
-/
"""


def body(text, start, stop):
    i = text.index(start) + len(start)
    j = text.rindex(stop)
    return text[i:j].strip('\n') + '\n'


def generate():
    main = read(PROPOSAL / 'Rule30DiagonalReversal.lean')
    omission = read(REVIEW / 'Omission.lean')
    full = read(PROPOSAL / 'FullTest.lean')
    close = f'end {NS}\n'
    assert main.endswith(close) and main.count(ANCHOR) == 1
    # The research block: everything after its `open` line, up to its closing `end`.
    block = body(omission, f'namespace {NS}\nopen Rule30Jen\n', close)
    assert block.startswith('/-! ## The largest omission rule')
    # FullTest without its header, namespace or Orbit; its declarations go in `namespace Full`.
    fbody = body(full, f'namespace {NS}.Full\nopen Rule30Jen\n', f'end {NS}.Full')
    orbit = 'def Orbit (x : Nat → Int → Bool) : Prop :=\n  ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1))\n\n'
    assert fbody.count(orbit) == 1 and orbit.strip() in block
    fbody = fbody.replace(orbit, '')
    out = main
    k = out.index(ANCHOR)
    out = out[:k + 1] + BULLETS + out[k + 1:]
    out = out[:-len(close)] + '\n' + block + '\n' + FULL_DOC + '\nnamespace Full\n\n' + fbody + '\nend Full\n\n' + close
    # Removing the additions gives R271's file back.
    back = out.replace(BULLETS, '', 1)
    back = back[:back.index('\n/-! ## The largest omission rule')] + close
    assert back == main, 'the R271 file is not preserved'
    assert '"' not in out and chr(92) not in out
    for word in ('claude', 'gpt', 'R27', 'M29', 'Rule30Submission', '.py', '.md', 'census', 'S49', 'proposal',
                 'sorry'):
        assert word.lower() not in out.lower(), ('internal name left in the module', word)
    return out


if __name__ == '__main__':
    text = generate()
    pathlib.Path(sys.argv[1]).write_text(text, encoding='utf-8')
    print('module written:', len(text.encode('utf-8')), 'bytes, sha256',
          hashlib.sha256(text.encode('utf-8')).hexdigest())
