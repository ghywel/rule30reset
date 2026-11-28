"""Emit the nine sparse G replays from the independently verified spike tables."""

import argparse
import json
from pathlib import Path

from seven_spaced_checks import FEED


def emit_certificate(base, destination):
    lines = [
        "module", "", "public import SevenSpikeGReplay", "",
        "@[expose] public section", "",
        "namespace SevenSpikeGCertificates",
        "open Ruliology.CellularAutomata Rule30MassCounterexamples Rule30PeriodTwoMass",
        "open SevenSpikeGReplay SevenSpikeMassUpper SevenSpacedCutoffs", "",
        "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
        "set_option exponentiation.threshold 120000", "",
    ]
    for k in range(9, 18):
        table = json.loads((base / f"spike-{k}.json").read_text())[0]
        leaves = {}
        for m, r, d in table["rules"]["G"]:
            period = max(m, table["lifts"][d][2])
            for residue in range(r, period, m):
                a = (residue - 3) % period
                leaves[a, period] = d
        end = 7 * max(p for _, p in leaves)
        stride = 28
        while end // stride > 512:
            stride *= 2
        count = end // stride
        state = (2**k << 2) | FEED[0]
        states = [state]
        mask = (2**44 - 1) << 2
        for t in range(1, end + 1):
            state = (state ^ ((state << 1) | (state << 2))) & mask | FEED[t % 28]
            if t % stride == 0:
                states.append(state)
        data = sum(x << (48*i) for i, x in enumerate(states))
        name = f"tape{k}"
        lines += [
            f"private def {name} : Tape := ⟨2^{k},{stride},{count},{hex(data)}⟩",
            f"private theorem certified{k} : Valid {name} := by",
            "  constructor <;> decide +kernel", "",
        ]

        def tree(a, p):
            if (a, p) in leaves:
                d = leaves[a, p]
                return f"(leaf {name} certified{k} {a} {p} {d} (by decide +kernel))"
            if p >= max(m for _, m in leaves):
                raise ValueError(f"missing residue at k={k}, a={a}, p={p}")
            return "(branch\n    " + tree(a, 2*p) + "\n    " + tree(a+p, 2*p) + ")"

        lines += [f"private theorem root{k} : Progression (2^{k}) 0 1 :=", "  " + tree(0, 1), "",
                  f"theorem deadline{k} (n : Nat) (hn : 0<n) :",
                  f"    ∃ d, d<44 ∧ gstep (tr (Suffix.row n (2^{k}))) (cut n+d)=false :=",
                  f"  finish root{k} (by decide +kernel) n hn", ""]
        print(f"offset {k}: {len(leaves)} leaves, {count} segments of {stride} ticks")
    lines += [
        "/-- The sharp mass witness uses the same tape as the upper bound. -/",
        "theorem witness_join : strip (2^17) 43 (join 551499) = 20465608033624 := by",
        "  have h := atTime_sound tape17 certified17 (join 551499) (by decide +kernel)",
        "  change tape17.atTime (join 551499) = strip (2^17) 44 (join 551499) at h",
        "  rw [project _ _ _ (by decide : 43≤44),←h]",
        "  decide +kernel", "",
        "/-- A failed full G test by lag 43 for every cut and every added-spike offset. -/",
        "theorem all_deadlines (n k : Nat) (hn : 0<n) :",
        "    ∃ d, d<44 ∧ gstep (tr (Suffix.row n (2^k))) (cut n+d)=false := by",
        "  by_cases far : 18≤k",
        "  · obtain ⟨i,hi,bad⟩ := SevenSpikeWindows.eighteen_white n (2^k) hn",
        "      (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 far))",
        "    exact ⟨i,by omega,bad⟩",
        "  by_cases near : k≤8",
        "  · by_cases z : k=0",
        "    · subst k",
        "      obtain ⟨i,hi,bad⟩ := next_ordinary n hn",
        "      exact ⟨i,by omega,bad⟩",
        "    · exact first_eight n k hn (by omega) near",
        "  have cases : " + " ∨ ".join(f"k={k}" for k in range(9, 18)) + " := by omega",
        "  rcases cases with " + " | ".join("rfl" for _ in range(9)),
        *(f"  · exact deadline{k} n hn" for k in range(9, 18)),
        "",
        "/-- Every fitted one-spike perturbation obeys the slope-seven mass intercept 23. -/",
        "theorem all_offsets (n k H : Nat) (hn : 0<n)",
        "    (fits : Suffix.row n (2^k)<2^H) (ok : GWord (tr (Suffix.row n (2^k))) H) :",
        "    H≤7*wt H (Suffix.row n (2^k))+23 :=",
        "  mass_upper_of_deadline n k H hn fits ok (all_deadlines n k hn)",
        "", "end SevenSpikeGCertificates", "",
    ]
    destination.write_text("\n".join(lines), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tables", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    emit_certificate(args.tables, args.destination)
