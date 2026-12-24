"""Produce the two slim S58 kit modules for a checkout with the revised S57."""

from pathlib import Path
import sys


def replace_block(source, start, end, replacement=""):
    first = source.index(start)
    last = source.index(end, first)
    return source[:first] + replacement + source[last:]


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 reuse_s57.py <empty-output-directory>")
    proposal = Path(__file__).resolve().parent.parent / "proposal"
    output = Path(sys.argv[1])
    output.mkdir(parents=True, exist_ok=True)
    relative = Path("Ruliology/CellularAutomata")
    target = output / relative
    target.mkdir(parents=True, exist_ok=True)
    source = (proposal / "Rule30BlackClockReach.lean").read_text()
    source = source.replace(
        "module\n", "module\npublic import Ruliology.CellularAutomata.Rule30ClockReach\n", 1
    )
    source = replace_block(source, "def Pair (", "private def view")
    source = replace_block(source, "private theorem liftClock ", "private theorem pullClock ")
    source = replace_block(source, "private theorem recurrent ", "/-- A nonwhite driver ")
    source = source.replace(":= recurrent law root", ":= Rule30ClockReach.recurrent_copy law root")
    source = replace_block(
        source, "/-- Gain `g` wheels", "/-! ### Moving-edge backward", "end\n\n"
    )
    namespace = "namespace Ruliology.CellularAutomata.Rule30BlackClockReach\n"
    source = source.replace(
        namespace, namespace + "open Rule30ClockReach (Pair Prefix cross depth onset boundary)\n", 1
    )
    (target / "Rule30BlackClockReach.lean").write_text(source)
    (target / "Rule30CoupledPeriodThreeLog.lean").write_bytes(
        (proposal / "PeriodThreeTraps.lean").read_bytes()
    )


if __name__ == "__main__":
    main()
