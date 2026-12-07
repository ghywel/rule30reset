"""Emit kernel-checkable singleton rows and small eastward sweep cones for the transition.

Usage: python3 finite_packets.py OUTPUT_DIR
Build ForestFiniteCheck.lean first. Compile TransitionRows.lean, then TransitionPackets.lean
with Lean 4.35.0 and the pinned #610 import tree. All expected clearances are checked
against the physical singleton through Rule30Window.row_testBit and Rule30RowForest.cut.
"""
import argparse
from pathlib import Path

K = 131000
INTERVAL = 512
# Each row (first root, last root, lower and upper clearance) is a contiguous plateau
# when the two clearances agree. The first row gives both ends of the last nonempty packet.
PLATEAUS = [(91809, 91809, 130265, 130370), (91841, 92097, 130467, 130467),
            (92129, 92129, 130712, 130712), (92161, 92193, 130795, 130795),
            (92225, 92257, 130858, 130858), (92289, 92321, 130995, 130995)]


def generate(out):
    out.mkdir(parents=True, exist_ok=True)
    roots = {first - 1: lo for first, _, lo, _ in PLATEAUS}
    roots.update({last: hi for _, last, _, hi in PLATEAUS})
    x = {r: -r for r in roots}
    traces = {r: [] for r in roots}
    # A row is needed only at a birth or a synchronous checkpoint.
    snapshots = set(range(0, max(roots.values()) + 1, INTERVAL)) | roots.keys()
    prev = None
    row = 1 << K
    with (out / 'TransitionRows.lean').open('w') as f:
        f.write('import ForestFiniteCheck\nopen RowForest.FiniteCheck Ruliology.CellularAutomata.Rule30Window\n')
        f.write('namespace RowForest.Transition\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\n')
        for t in range(max(roots.values()) + 1):
            if t in snapshots:
                f.write(f'def row{t} : Nat := 0x{row:x}\n')
                if prev is None:
                    f.write(f'theorem eq{t} : row {K} {t} = row{t} := by decide +kernel\n')
                else:
                    n = t - prev
                    f.write(f'theorem eq{t} : row {K} {t} = row{t} :=\n'
                            f'  (rows_more {K} {prev} {n}).trans ((congrArg (stepRows {n}) eq{prev}).trans '
                            f'(by decide +kernel))\n')
                prev = t
            if t >= min(roots):
                for r in roots:
                    if t < r or x[r] > 0:
                        continue
                    start = x[r]
                    if t == r or t % INTERVAL == 0:
                        traces[r].append((t, start))
                    while x[r] <= 0:
                        white = not row & (1 << (K + x[r]))
                        x[r] += 1
                        if white:
                            break
                    if x[r] == 1:
                        end = t + int(white)
                        assert end == roots[r], (r, end, roots[r])
                        traces[r].append((end, 1))
            row = (row << 1) ^ (row | (row >> 1))
        f.write('end RowForest.Transition\n')

    with (out / 'TransitionPackets.lean').open('w') as f:
        f.write('import TransitionRows\nopen RowForest.FiniteCheck RowForest.PacketBridge\n')
        f.write('open Ruliology.CellularAutomata.Rule30RowForest\nnamespace RowForest.Transition\n')
        f.write('set_option maxHeartbeats 0\nset_option maxRecDepth 200000\n')
        for r, points in sorted(traces.items()):
            assert points[0] == (r, -r) and points[-1] == (roots[r], 1)
            f.write(f'theorem clearance_{r} : clearance {r} = {roots[r]} := by\n')
            f.write(f'  have a0 : cut {r} (-{r}) 0 = {r} := rfl\n')
            for j in range(1, len(points)):
                t, x0 = points[j - 1]
                end, x1 = points[j]
                d = x0 + r
                width = x1 - x0
                offset = K + x0
                assert width > 0
                f.write(f'  have c{j} : cut {t} ({x0}) {width} = {end} :=\n'
                        f'    (physical_chunk {K} {t} {offset} {width} (by decide)).trans '
                        f'(by rw [eq{t}]; decide +kernel)\n'
                        f'  have a{j} : cut {r} (-{r}) {d+width} = {end} := '
                        f'@extend_cut {r} {t} {d} {width} (-{r}) ({x0}) a{j-1} (by decide) {end} c{j}\n')
            f.write(f'  exact a{len(points)-1}\n')
        f.write('end RowForest.Transition\n')
    print(len(roots), 'clearances;', sum(len(s)-1 for s in traces.values()), 'sweep segments')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', type=Path)
    generate(cli.parse_args().directory)
