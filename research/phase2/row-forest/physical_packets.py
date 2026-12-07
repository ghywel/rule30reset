"""Read the transition packets directly from ordinary singleton rows, in fixed spatial coordinates."""
from array import array


def main():
    sources = range(91809, 92354, 32)
    roots = sorted({r for s in sources for r in (s-1, s)})
    position = {r: -r for r in roots}
    arrivals = {r: array("I") for r in roots}
    # Vacuum to either side for every time we visit. Bit origin is fixed throughout.
    horizon = 2*max(roots)+2
    origin = horizon+1
    row = 1 << origin
    for t in range(horizon+1):
        if t >= roots[0]:
            bits = row.to_bytes((2*origin+8)//8, "little")
            for r in roots:
                if t < r:
                    continue
                while position[r] <= 0:
                    j = origin+position[r]
                    white = 1-((bits[j//8] >> (j%8)) & 1)
                    arrivals[r].append(t+white)
                    position[r] += 1
                    if white:
                        break
            if all(position[r] > 0 for r in roots):
                break
        row = (row << 1) ^ (row | (row >> 1))

    print("source  previous_clearance  clearance  packet_length  first_merge_depth")
    for s in sources:
        a, b = arrivals[s-1], arrivals[s]
        assert len(a) == s and len(b) == s+1
        first = next((i+2 for i, (older, younger) in enumerate(zip(a, b[1:]))
                      if older == younger), None)
        length = b[-1]-a[-1]
        if s == 91809:
            assert (a[-1], b[-1]) == (130265, 130370)
        else:
            assert length == 0
        if s in (92321, 92353):
            assert first == {92321: 67402, 92353: 62579}[s]
        print(s, a[-1], b[-1], length, first)


if __name__ == "__main__":
    main()
