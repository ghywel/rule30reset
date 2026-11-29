# claudeCloud_walls_pack.py: packs data-walls-full.json (from claudeCloud_walls_data.c) into the compact block the
# page embeds.  usage: python3 claudeCloud_walls_pack.py data-walls-full.json > walls-data.js
import json, sys
d = json.load(open(sys.argv[1]))
w1 = [{"w": r["w"], "n": r["total"], "late": r["latest"], "row": r["latestRow"], "after": r["afterSupport"], "h": r["hist"]} for r in d["w1"]["rows"]]
cp = d["w2"]["checkpoints"]
ser = [[round(v, 5) for v in s["frac"]] for s in d["w2"]["series"]]
fronts = [[[p[0], p[1]] for p in f] for f in d["w4"]["fronts"][:8]]
left = d["w5"]["left"]
out = {
  "w1": w1,
  "w2": {"T": d["w2"]["T"], "cp": cp, "seed": ser[0], "rand": ser[1:], "marks": d["w2"]["marks"], "first": d["w2"]["first256"]},
  "w4": {"words": d["w4"]["words"], "fronts": fronts, "TF": 4096},
  "w5": {"lper": [x[1] for x in left], "lset": [x[2] for x in left], "rper": [x[1] for x in d["w5"]["right"]]},
}
s = json.dumps(out, separators=(",", ":"))
print("const DATA=" + s + ";")
