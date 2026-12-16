"""Test the three essay examples locally without importing a notebook or posting."""
import re
import subprocess
from pathlib import Path

source = Path(__file__).with_name("essay-draft.md").read_text()
examples = re.findall(r"```wl\n(.*?)\n```", source, re.S)[:3]
assert len(examples) == 3
wl = "\n".join("v%d = (\n%s\n);" % (i, ex) for i,ex in enumerate(examples))
wl += """
ok = Head[v0] === Grid && Head[v1] === Graphics &&
  v2 === ConstantArray[{5,6,5,7},5] &&
  (rowValue /@ Take[rows,5]) === {1,3,9,27,145} &&
  And @@ Table[rowValue[rows[[t+1]]] == 3 rowValue[rows[[t]]] - 2 rowValue[marks[rows[[t]]]], {t,64}] &&
  Count[Flatten[coloured /@ Take[rows,32]],2] == 96;
If[TrueQ[ok], Print["examples passed"], Print["example check failed"]; Exit[1]];
"""
subprocess.run(["wolframscript", "-code", wl], check=True)
