"""Rebuild the S44 core and audit its headlines, with an optional real-valued layer."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

SRC = Path(__file__).resolve().parent
ROOT = SRC.parents[3]
CORE = {
    "CubeBoundary": ["CubeBoundary.Table.entropy_influence"],
    "CubeTable": ["CubeBoundary.changes_tab"],
    "CubeRotation": ["CubeBoundary.sumx_rotate"],
    "FlipRecord": ["FlipRecord.eastern_pivotal_iff", "FlipRecord.western_pivotal",
                   "FlipRecord.common_drive_iff"],
    "PhysicalEntropy": ["PhysicalEntropy.entropy_reach"],
    "OriginMean": ["OriginMean.threshold_window", "OriginMean.record_tail",
                   "OriginMean.recenter_mean", "OriginMean.entropy_origin_record"],
    "FirstHitLower": ["FirstHitLower.first_contact", "FirstHitLower.paired_errors",
                      "FirstHitLower.one_gain","FirstHitLower.finite_forecast_bound"],
    "FirstHitMean": ["FirstHitMean.origin_record_forecast","FirstHitMean.origin_band_forecast"],
    "WesternFibre": ["WesternFibre.seed_agrees"],
    "PairFibre": ["PairFibre.physical_fibre", "PairFibre.physical_unique"],
    "DrivenCollision": ["DrivenCollision.pair_eq_iff"],
    "CubeCollision": ["CubeCollision.squared_mass_collision"],
    "EastCorner": ["EastCorner.split","EastCorner.explicit_split"],
    "CornerGates": ["CornerGates.unique_assignment","CornerGates.event_independent"],
    "CornerGateFibre": ["CornerGateFibre.physical_split"],
    "CornerDeficit": ["CornerDeficit.word_deficit"],
    "CornerOrder": ["CornerOrder.mass_order","CornerOrder.changes_order"],
    "CornerPhysical": ["CornerPhysical.events_le_triples"],
    "CornerGateCore": ["CornerGateCore.winner_mass"],
    "CornerPhysicalCount": ["CornerPhysicalCount.physical_triples","CornerPhysicalCount.physical_product"],
    "CornerSharp": ["CornerSharp.product_one","CornerSharp.product_two"],
}
SUPPORT = {
    "ContactRate": ["ContactRate.layers_balance"],
    "DrivenObstruction": ["DrivenObstruction.coalesced", "DrivenObstruction.shielded_prefixes"],
    "AntiDiagonalFloor": ["AntiDiagonalFloor.failure_in_each_face"],
    "PairRateChannel": ["PairRateChannel.block_inverse", "PairRateChannel.block_physical",
                        "PairRateChannel.gap_two_determined"],
    "ChannelCollision": ["PairRateChannel.collision_bounds","PairRateChannel.forecast_bound"],
    "ChannelPivots": ["PairRateChannel.terminal_fibre","PairRateChannel.canonical_count_fibre"],
}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--kit", type=Path, default=ROOT/"Rule30PrizeKit")
    ap.add_argument("--scratch", type=Path)
    ap.add_argument("--kit-library",type=Path,
                    help="reuse an already built kit library; by default every imported kit source is rebuilt")
    ap.add_argument("--mathlib-packages", type=Path,
                    help="Lake packages directory containing compiled Mathlib at the kit's pin")
    ap.add_argument("--support", action="store_true", help="also check the accompanying research")
    args = ap.parse_args()
    kit = args.kit.resolve()
    groups = dict(CORE)
    if args.support:
        groups.update(SUPPORT)
    library_paths = []
    if args.mathlib_packages:
        packages = args.mathlib_packages.resolve()
        pin = next(r["rev"] for r in json.loads((kit/"lake-manifest.json").read_text())["packages"]
                   if r["name"]=="mathlib")
        actual = subprocess.check_output(["git","-C",packages/"mathlib","rev-parse","HEAD"],text=True).strip()
        if actual != pin:
            raise RuntimeError(f"Mathlib checkout {actual} differs from the kit pin {pin}")
        library_paths = [str(d/".lake/build/lib/lean") for d in packages.iterdir()
                         if (d/".lake/build/lib/lean").is_dir()]
        groups["ShannonRecord"] = ["ShannonRecord.fair_pair_bits_le_origin_record"]
        groups["CollisionBits"] = ["CollisionBits.collision_entropy_record"]
        groups["ForecastBits"] = ["ForecastBits.record_gain_le_conditional"]
        groups["EastDependence"] = ["EastDependence.record_decomposition","EastDependence.posterior_nonneg"]
        groups["DrivenCollisionBits"] = ["DrivenCollisionBits.factor_four","DrivenCollisionBits.mask_probability",
                                         "DrivenCollisionBits.driven_entropy_record"]
        groups["CornerGateCount"] = ["CornerGateCount.gate_count"]
        groups["CornerBits"] = ["CornerBits.table_deficit","CornerBits.physical_of_product"]
        groups["CornerPhysicalFinal"] = ["CornerPhysicalFinal.physical_dependence_floor",
                                        "CornerPhysicalFinal.strict_ceiling"]
    if args.kit_library:
        library = args.kit_library.resolve()
        if not (library/"Ruliology/CellularAutomata/Rule30LightCone.olean").is_file():
            raise ValueError("kit library must contain the compiled Rule30LightCone module")
        library_paths.insert(0,str(library))
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        out = Path(tmp).resolve()
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(out),*library_paths])}
        built = set()

        def build(name):
            if name in built or name == "Init" or name.startswith("Mathlib."):
                return
            if args.kit_library and name.startswith("Ruliology."):
                return
            root = kit/"lean" if name.startswith("Ruliology.") else SRC
            if name == "TracePairs":
                root = SRC.parents[1]/"entangled-pairs"
            file = Path(*name.split(".")).with_suffix(".lean")
            source = root/file
            for dep in re.findall(r"^(?:public )?import ([\w.]+)",source.read_text(encoding="utf-8"),re.M):
                build(dep)
            target = out/file.with_suffix(".olean")
            target.parent.mkdir(parents=True,exist_ok=True)
            print(f"Building {name}",flush=True)
            subprocess.run(["lean","-R",root,"-o",target,source],env=env,check=True)
            built.add(name)

        for name in groups:
            build(name)
        names = [n for g in groups.values() for n in g]
        audit = out/"Audit.lean"
        audit.write_text("\n".join([*(f"import {m}" for m in groups),
                                    *(f"#print axioms {n}" for n in names)])+"\n",encoding="utf-8")
        output = subprocess.check_output(["lean",audit],env=env,text=True)
        print(output,end="")
        for name in names:
            line = next((l for l in output.splitlines() if l.startswith(f"'{name}' ")), "")
            match = re.search(r"depends on axioms: \[([^\]]+)\]",line)
            if match and set(match[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
                continue
            if "does not depend on any axioms" not in line:
                raise RuntimeError(f"Unexpected audit for {name}: {line}")
        print(f"Rebuilt {len(built)} modules. Audited {len(names)} declarations.")


if __name__ == "__main__":
    main()
