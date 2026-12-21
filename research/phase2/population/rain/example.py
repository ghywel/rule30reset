"""Population and the number of live chains near tick 32."""

from pathlib import Path
import runpy

model = runpy.run_path(str(Path(__file__).with_name("countdown.py")))
x = {0}
h = set()
print("tick B L D P H P-H J0 J1 J2+ lost starts finishes")
for t in range(1, 38):
    y = model["tick"](x)
    a = model["encode"](y)
    k = {j for j in y if j - 1 not in y and j - 2 in y}
    c = len(h - k)
    cohort = [sum(min(a[j], 2) == i for j in y - x) for i in range(3)]
    new, last = cohort[0] + cohort[1], len(x - y) - c
    assert len(y) - len(k) == len(x) - len(h) + new - last
    if t >= 30:
        print(
            t,
            len(y - x),
            len(y & x),
            len(x - y),
            len(y),
            len(k),
            len(y) - len(k),
            *cohort,
            c,
            new,
            last,
        )
    x, h = y, k
