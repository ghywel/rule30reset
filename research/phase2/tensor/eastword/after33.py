"""Universal finite one-way exclusion for alternating Rule 30 right halves.

A sample is a white-centre row, two physical ticks apart.  A pulse is +1=1
in a sample.  The gap word 33 reads 1001001 in the sample trace.  Start
this word at any sample s >= 1, so the row at sample s is the image of a
previous white-centre row under one double step.  From s+6 inclusive even
an arbitrarily distant later pulse cannot start gap 4 or gap word 22.

No recurrence argument, SCC computation, initial support assumption or
nonconstructive cutoff is needed.  Run with standard Python 3.
"""
W = 20
N = 1 << W
MASK = N - 1


def step(x):
    # Low bits are +1,+2,...,+W,+W+1,+W+2 on a white-centre row.
    # The low W+1 bits of y are exact. The new centre is black.
    y = (x << 1) ^ (x | x >> 1)
    return (((y << 1) | 1) ^ (y | y >> 1)) & MASK


def edges(s):
    # The two arbitrary bits belong to the same row as s.
    # A fresh choice at every double step overestimates physical paths.
    return (step(s + j*N) for j in range(4))


def read_from_pulse(states, suffix):
    # 'suffix' excludes the first pulse but includes the terminal pulse.
    states = {s for s in states if s & 1}
    for bit in suffix:
        states = {y for x in states for y in edges(x) if (y & 1) == int(bit)}
    return states


def closure(states):
    seen = set(states)
    stack = list(seen)
    while stack:
        for y in edges(stack.pop()):
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def main():
    age_one = {step(x) for x in range(4*N)}
    terminal = read_from_pulse(age_one, "001001")
    after = closure(terminal)
    print("age one, terminal 33, closure", len(age_one), len(terminal), len(after))
    assert (len(age_one), len(terminal), len(after)) == (328071, 2671, 18504)
    for word, suffix in [("4", "0001"), ("22", "0101")]:
        ends = read_from_pulse(after, suffix)
        print("possible endpoints for", word, len(ends))
        assert not ends


if __name__ == "__main__":
    main()
