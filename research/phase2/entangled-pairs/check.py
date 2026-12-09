"""Rebuild the pair theorems against the source of the pinned Rule30PrizeKit."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

CLAIMS = {
    "SeparatedCopies": ["SeparatedCopies.arbitrarily_far_changing_copies", "SeparatedCopies.distant_neighbour_signal"],
    "CentreCopies": ["CentreCopies.centre_many_copies"],
    "TracePairs": ["TracePairs.pair_fibre", "TracePairs.joint_fibre", "TracePairs.exists_busy_twins"],
    "EdgePairs": ["EdgePairs.seven_phase", "EdgePairs.lagged_copy", "EdgePairs.finite_word_east"],
    "predictiveRay": ["PairRay.four_step_change", "PairRay.one_step_change", "PairRay.five_decoder_correct_count"],
    "StripReset": ["StripReset.determined"],
    "PrizePartner": ["PrizePartner.problem1_of_partner"],
    "BlackForecast": ["BlackForecast.black_exact", "BlackForecast.expected_error_bound",
                      "BlackForecast.best_fixed_bound", "BlackForecast.sharp_after_reset"],
    "PrizeSignal": ["PrizeSignal.next_at_black", "PrizeSignal.next_at_black_21",
                    "PrizeSignal.black_after", "PrizeSignal.centre_alone_ambiguous"],
    "StripExperts": ["StripExperts.physical_forecast", "StripExperts.physical_total"],
    "PlusTwoWindow": ["PlusTwoWindow.east_exact", "PlusTwoWindow.centre_exact",
                      "PlusTwoWindow.two_updates_insufficient"],
    "ThreeForecast": ["ThreeForecast.pair_causal", "ThreeForecast.physical_bounds",
                      "ThreeForecast.physical_eventual", "ThreeForecast.plusTwo_causal",
                      "ThreeForecast.physical_plus_two_bounds"],
    "SidewaysCone": ["SidewaysCone.cone", "SidewaysCone.last_near_bit",
                     "SidewaysCone.single_front", "SidewaysCone.single_outside"],
}


def main():
    src = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kit", type=Path, default=src.parents[2]/"Rule30PrizeKit")
    ap.add_argument("--scratch", type=Path)
    args = ap.parse_args()
    kit = args.kit.resolve()/"lean"
    built = set()
    with tempfile.TemporaryDirectory(dir=args.scratch) as directory:
        out = Path(directory)
        env = {**os.environ, "LEAN_PATH": str(out)}

        def build(name):
            if name in built or name == "Init":
                return
            root = kit if name.startswith("Ruliology.") else src
            file = Path(*name.split(".")).with_suffix(".lean")
            for dep in re.findall(r"^(?:public )?import ([\w.]+)", (root/file).read_text(encoding="utf-8"), re.M):
                build(dep)
            target = out/file.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "-R", root, "-o", target, root/file], check=True, env=env)
            built.add(name)

        for name in CLAIMS:
            build(name)
        names = [claim for group in CLAIMS.values() for claim in group]
        lines = [f"import {name}" for name in CLAIMS] + [f"#print axioms {name}" for name in names]
        audit = out/"Audit.lean"
        audit.write_text("\n".join(lines)+"\n", encoding="utf-8")
        report = subprocess.check_output(["lean", audit], env=env, encoding="utf-8")
        print(report, end="")
        for name in names:
            deps = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", report)
            if deps and set(deps[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
                continue
            if f"'{name}' does not depend on any axioms" not in report:
                raise ValueError(f"Unexpected axiom audit for {name}")
        print(f"Rebuilt {len(built)} modules and checked {len(names)} claims.")


if __name__ == "__main__":
    main()
