"""claudeM5: S66's source with its 249 rows written out as literals. usage: make.py gen SRC OUT | make.py lit SRC ROWS OUT"""
import sys
mode, src = sys.argv[1], open(sys.argv[2], encoding="utf-8").read()
i = src.index("private meta def deepest")
last = "  return ← Meta.mkListLit (mkConst ``Nat) (recorded.map mkRawNatLit)\n"
k = src.index(last) + len(last)
if mode == "gen":
    j = src.index("  return out\n", i) + len("  return out\n")
    body = src[i:j].replace("private meta def", "private def")
    body += '\n#eval IO.println (String.join (recorded.map fun n => "0x" ++ String.ofList (Nat.toDigits 16 n) ++ "\\n"))\n'
    open(sys.argv[3], "w", encoding="utf-8").write(body)
else:
    rows = [l.strip() for l in open(sys.argv[3]) if l.startswith("0x")]
    assert len(rows) == 249, len(rows)
    doc = "/-- Entry t packs the ancestors at depth 1 + 4096t. -/\nprivate noncomputable def rows : List Nat := [\n"
    out = (src[:i] + doc + ",\n".join(rows) + "]\n" + src[k:]).replace("import Lean.Elab.Term\n", "")
    open(sys.argv[4], "w", encoding="utf-8").write(out)
    print(len(out.encode()), "bytes")
