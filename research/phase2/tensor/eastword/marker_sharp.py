"""Two controls for sharpness of 121 in the freely driven width-32 strip.

Also checks a finite right half realizing one 120-tick interval lacking
a complete marker. No claim about recurrence in the finite right half.
"""
from itertools import product

MARKER = "1001101000100110"
INITIAL = 0x398ff7886
BASE = 0xed010dca
CONTROLS = ("01110000212121010010011010120101000002010002101200101",
            "100201011100111101012101000002010002101200101")

def bits(x, n):
    return [(x >> j) & 1 for j in range(n)]

def tick(row, boundary):
    return [left ^ (middle | right)
            for left, middle, right in zip([boundary]+row, row, row[1:])]

def require(ok):
    if not ok:
        raise ValueError("witness failed")

def finite():
    # One extra initial zero per physical update suffices by finite speed.
    row = bits(INITIAL, INITIAL.bit_length()+124)
    east = ""
    for t in range(124):
        if t == 1:
            require(row[:32] == bits(BASE, 32))
        east += str(row[0])
        row = tick(row, 1-t%2)
    require([i for i in range(124) if east.startswith(MARKER, i)] == [2, 108])
    require(MARKER not in east[3:123])
    print("Finite right half: marker starts 2 and 108, no complete copy in [3,123)")

def loop(digits):
    row = bits(BASE, 32)
    east = ""
    for d in digits:
        row += bits(int(d), 2)
        for c in (0, 1):
            east += str(row[0])
            row = tick(row, c)
    require(row == bits(BASE, 32))
    return east

def check():
    finite()
    a, b = map(loop, CONTROLS)
    require((len(a), len(b)) == (106, 90))
    for x, y in product((a, b), repeat=2):
        z = x+y
        require([i for i in range(len(x)) if z.startswith(MARKER, i)] == [1])
        require([i for i in range(0, len(x), 2)
                 if z[i:i+12:2] == "100001"] == [4])
        if x == a:
            require(MARKER not in z[2:122])
    print("Width 32: all loop seams verified, start spacings 106 and 90 ticks")
    print("The sampled gate reads 100001 once per loop, at sample 2")

if __name__ == "__main__":
    check()
