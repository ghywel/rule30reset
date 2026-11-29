"""Emit the event-aware rank tables and coverage witnesses for the 27-cell band."""

import argparse
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "modulus-two"))
from claudeM5_two_certs import bits, class_record, components, lean_lag, lean_list, pack, permit, step
from physical_cert_holes import TEMPLATES, spin
from survivor_frames import calendars

SHORT = (
    "000120", "021000", "010020", "002010", "011121", "020010",
    "0200010", "0111121", "0111120", "01211111", "02000010", "02101110",
    "000000210", "021011110", "000020001", "0111111211", "0000200001",
    "0000021011", "02000000010", "01111121111", "000000200000",
)
# Six constrained west cells, the proposed mixed cell, four phase-zero
# cells and the added free eastern cell.
FINAL = "000000200002"


def certificate(word):
    width = len(word)
    middle = word.index(2)
    base = 1 << width
    masks = [permit(word, p) | permit(word, 2) for p in (0, 1)]
    edges = []
    for p, allowed in enumerate(masks):
        for row in range(base):
            destinations = {step(width, a, b, row) for a in (0, 1) for b in (0, 1)}
            edges.append(sorted((1-p)*base+v for v in destinations if row & ~v & ~allowed == 0))
    component, heights, info = components(edges, lambda i: i % base, width)
    leaders = {}
    positions = {}
    records = [0]
    reasons = [0]
    kinds = Counter()
    for c, (period, levels, fixed) in sorted(info.items()):
        leaders[c] = len(records)
        if fixed is not None:
            records.append(class_record(fixed[0], period, fixed[1]))
            reasons.append(0)
            positions.update((v, offset % period) for v, offset in levels.items())
            kinds["periodic pair"] += 1
            continue
        pairs = 0
        falls = 0
        for u in levels:
            row = u % base
            pairs |= row & (row >> 1)
            if row >> middle & 1:
                for v in edges[u]:
                    if component[v] == c and not ((v % base) >> middle & 1):
                        falls |= 1 << (u // base)
        absent_pair = next((j+1 for j in range(width-1) if not pairs >> j & 1), None)
        if absent_pair is not None:
            reason = absent_pair
            kinds["black pair absent"] += 1
        else:
            absent_phase = next((p for p in (0, 1) if not falls >> p & 1), None)
            if absent_phase is None:
                raise ValueError(f"unexcluded component at {word}, {c}, {len(levels)} vertices")
            reason = 33 + absent_phase
            kinds["middle phase absent"] += 1
        records.append(class_record(0, 1, [0]))
        reasons.append(reason)
    rb = bits(max(heights))
    cb = bits(len(records)-1)
    rows = [heights[c] | (leaders.get(c, 0) << rb) | (positions.get(v, 0) << (rb+cb))
            for v, c in enumerate(component)]
    print("".join(map(str, word)), len(rows), dict(kinds), flush=True)
    return (dict(labels=word, rb=rb, cb=cb, perms=pack(masks, width),
                 nodes=pack(rows, rb+cb+5), classes=pack(records, 72)),
            middle, pack(reasons, 7))


def build_data(output):
    rows = ["""module

public import PhysicalRecurrence

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FallParities

open Rule30StripCertificates

set_option maxHeartbeats 0
set_option maxRecDepth 100000"""]
    words = tuple(tuple(map(int, w)) for w in SHORT + (FINAL,))
    for j, word in enumerate(words):
        raw, middle, reasons = certificate(word)
        name = f"event{j}"
        rows.append(lean_lag(name + "Raw", raw).replace("def", "private def", 1))
        rows.append(f"private def {name} : EventCert := ⟨{name}Raw, {middle}, {hex(reasons)}⟩")
        rows.append(f"private theorem {name}Checked : {name}.check = true := by decide +kernel")
    pairs = [f"({lean_list(w)}, {w.index(2)})" for w in words]
    rows.append("def eventWords : List (List Nat × Nat) := [" + ", ".join(pairs) + "]")
    rows.append("""private theorem labels_at {w : List Nat} (h : ∀ j : Fin w.length, w.getD j.val 0 ≤ 2) :
    ∀ j, j<w.length → w.getD j 0≤2 := fun j hj => h ⟨j,hj⟩

theorem excludes_event_word {w : List Nat} {m : Nat} (hw : (w,m) ∈ eventWords)
    (i : Int) (p : Fin 2) (tail : Tail i (spinWord p w)) (both : BothFalls (i+m)) : False := by
  simp only [eventWords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
  rcases hw with """ + "|".join(["⟨rfl,rfl⟩"] * len(words)) + """
  all_goals
    obtain ⟨s,late⟩ := align_tail p (labels_at (by decide +kernel)) tail
    first
""" + "\n".join(f"    | exact EventCert.excludes event{j}Checked s i late both"
                for j in range(len(words))))
    rows.append("end Ruliology.CellularAutomata.Rule30FallParities")
    output.write_text("\n\n".join(rows)+"\n", encoding="utf8", newline="\n")


def build_cover(output):
    rows = ["""module

public import PhysicalBand27Cover
import all Ruliology.CellularAutomata.Rule30Certificates.FallParityData

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30FallParities

open Rule30StripCertificates

set_option maxHeartbeats 0
set_option maxRecDepth 100000"""]
    base = (0,)*7 + (1,) + (0,)*7
    old = (base+(0,), base+(1,)) + tuple(tuple(map(int, w)) for w in TEMPLATES)
    words = old + tuple(tuple(map(int, w)) for w in SHORT + (FINAL,))
    by_pattern = [(i, q, spin(word, q)) for i, word in enumerate(words) for q in (0, 1)]

    def matching(l, r, p, q):
        whole = spin(l, p) + (2,) + spin(r, q) + (2,)
        for i, phase, word in by_pattern:
            offsets = range(29-len(word)) if i < len(old) else (len(l)-word.index(2),)
            for k in offsets:
                if 0 <= k and whole[k:k+len(word)] == word:
                    return i + 64*k + 2048*phase
        raise ValueError(whole)

    menus = calendars()
    menu = "\n".join(f"  | {w} => [" + ", ".join(lean_list(word) for word in menus[w]) + "]"
                     for w in range(4, 23))
    rows.append("def menu27 : Nat → List (List Nat)\n" + menu + "\n  | _ => []")
    rows.append("""theorem menu27_valid {w : Nat} (lo : 4≤w) (hi : w≤22) :
    ClassifiesAny w 2 (menu27 w) := by
  have h : """ + " ∨ ".join(f"w={w}" for w in range(4, 23)) + """ := by omega
  rcases h with """ + "|".join(["rfl"] * 19) + """
  all_goals first """ + " ".join(f"| exact cls{w}" for w in range(4, 23)))
    for lw in range(4, 23):
        rw = 26-lw
        tabs = [[matching(l, r, p, q) for r in menus[rw] for p in (0, 1) for q in (0, 1)]
                for l in menus[lw]]
        dt = f"records{lw}"
        rows.append(f"private def {dt} : List Nat := [" + ",\n  ".join(hex(pack(a, 12)) for a in tabs) + "]")
        rows.append(f"private theorem check{lw} : checkFlanks27 {lw} {rw} (menu27 {lw}) (menu27 {rw}) {dt}=true := by decide +kernel")
        print(f"split {lw}+1+{rw}: {sum(map(len, tabs))} matches", flush=True)
    rows.append("""theorem checked_menu27 {a b : Nat} (ha : 4≤a) (hA : a≤22) (sum : a+1+b=27) :
    ∃ tables, checkFlanks27 a b (menu27 a) (menu27 b) tables=true := by
  have h : """ + " ∨ ".join(f"a={w}" for w in range(4, 23)) + """ := by omega
  rcases h with """ + "|".join(["rfl"] * 19))
    for lw in range(4, 23):
        rows.append(f"  · have eq : b={26-lw} := by omega\n    subst b\n    exact ⟨records{lw},check{lw}⟩")
    rows.append("end Ruliology.CellularAutomata.Rule30FallParities")
    output.write_text("\n\n".join(rows)+"\n", encoding="utf8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("data", "cover"))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    (build_data if args.mode == "data" else build_cover)(args.output)
