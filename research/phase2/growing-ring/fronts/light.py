"""Rows that move one cell right per tick, up to a time period T, and are the checkerboard far to the right.

Follow the cells that lie one behind the other on lines of light speed, from the right. A line C is fixed by the two
lines A, B before it: C(t+1) = C(t) xor (A(t) or B(t)). On the checkerboard neighbours alternate in opposite phase. The
first line that leaves the checkerboard has the phase of its neighbour, whatever stands farther left. In a row of period T
every line closes after T ticks. The walk below lists all lines that do. It ends, so no such row exists for these T.
"""
import sys


def tree(T):
    alt = tuple(i & 1 for i in range(T))
    nodes = depth = clean = 0
    todo = [(alt, alt, 0)]
    while todo:
        a, b, d = todo.pop()
        nodes += 1
        depth = max(depth, d)
        for bit in (0, 1):
            c = [bit]
            for t in range(T):
                c.append(c[-1] ^ (a[t] | b[t]))
            if c[T] == c[0]:
                c = tuple(c[:T])
                clean += all(c[t] != c[t - 1] and a[t] != c[t] for t in range(T))
                todo.append((c, a, d + 1))
    return nodes, depth, clean


for T in map(int, sys.argv[1:]):
    print('period', T, 'pairs %d, depth %d, checkerboard again %d' % tree(T), flush=True)
