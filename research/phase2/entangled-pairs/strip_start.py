"""Recheck the −16/0 singleton endpoint certificate from time zero."""
WEST = "0000000000000000110111001100"
CENTRE = "1101110011000101100100111010"
COUNT = [32768,16384,8192,6412,3214,1588,822,793,718,367,184,182,177,166,
         79,78,39,23,23,23,13,13,13,8,3,2,2,1]


def rule(left, middle, right):
    return left ^ (middle | right)


def actual_words():
    black = {0}
    west, centre = [], []
    for t in range(28):
        west.append(str(int(-16 in black)))
        centre.append(str(int(0 in black)))
        if t == 27:
            packed = sum(1 << (x+15) for x in range(-15,0) if x in black)
        black = {x for x in range(-t-1,t+2)
                 if rule(x-1 in black,x in black,x+1 in black)}
    return "".join(west), "".join(centre), packed


def certify():
    west, centre, actual = actual_words()
    assert (west,centre) == (WEST,CENTRE)
    states = set(range(1 << 15))
    counts = [len(states)]
    for t in range(27):
        a,b,c = int(west[t]),int(centre[t]),int(centre[t+1])
        new = set()
        for v in states:
            # Little-endian positions are west-to-east. At black B, the
            # eastern update is independent of the cell beyond the strip.
            if b and rule(v >> 14,b,0) != c:
                continue
            line = a | (v << 1) | (b << 16)
            out = sum(rule((line >> (j-1)) & 1, (line >> j) & 1,
                           (line >> (j+1)) & 1) << (j-1) for j in range(1,16))
            new.add(out)
        states = new
        counts.append(len(states))
    assert counts == COUNT and states == {actual} == {0x14b9}
    print(f"At tick 27 all survivors agree on the 15 bits: 0x{actual:04x}")


if __name__ == "__main__":
    certify()
