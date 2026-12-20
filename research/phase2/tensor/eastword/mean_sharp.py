"""Return controls for the width-34 strip. Both begin at a white tick."""
from itertools import product
from marker_sharp import MARKER, bits, require, tick

BASE34 = 0x1090dca
A = "0023023333332333332333323303020333332302303003333"
B = ("233032030333323302330203230033302330333333030030"
     "33333033323030333033300200333332300233303330")

def loop34(word):
    row = bits(BASE34, 34)
    east = ""
    for d in word:
        row += bits(int(d), 2)
        for c in (0, 1):
            east += str(row[0])
            row = tick(row, c)
    require(row == bits(BASE34, 34))
    return east

a, b = map(loop34, (A, B))
for x, y in product((a,b), repeat=2):
    z = x+y
    require((len(a), len(b)) == (98, 184))
    expected = [1] if x == a else [1, 99]
    require([i for i in range(len(x)) if z.startswith(MARKER, i)] == expected)
    require([i for i in range(0, len(x), 2) if z[i:i+12:2] == "100001"]
            == [i+3 for i in expected])
print("Width 34: return loops give sample spacings [49] and [49,43]")
