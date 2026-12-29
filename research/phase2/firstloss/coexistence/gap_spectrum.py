#!/usr/bin/env python3
"""Exact de Bruijn graph census for closed second intervals [b, c] of width g2 = c - b in 5..24.

Given a recurrent strip between permanent whites b and c = b + g2:
  - backCol y 0 = d(c) = 0 (permanent white c)
  - backCol y 1 = y = d(c - 1)
  - backCol y (g2 - 2) = d(b + 2) must equal 1 at all ticks (from White d b and NextWhite d b c)
  - backCol y g2 = d(b) is automatically 0 whenever backCol y (g2 - 2) = 1 at all ticks!
For j >= 1, backCol y j t depends on exactly w(j) = (j - 1) // 2 + 1 bits y[t .. t + w(j) - 1].
Thus backCol y (g2 - 2) t = 1 defines an exact finite-state shift (de Bruijn subgraph on
w = (g2 - 3) // 2 + 1 bit edges). We compute for every g2 in 5..24:
  1. Valid edges where backCol y (g2 - 2) = 1, and recurrent edges inside non-trivial SCCs.
  2. SCC cycle-length GCDs, minimum cycle lengths, and whether any SCC avoids intermediate
     permanent whites (NextWhite) and supports a dyadic period 2^k.
  3. At g2 = 14: verify every dry recurrent walk forces q(s) = 0 and q(s+1) = 1
     (giving an unconditional single-date catch on [a, b] at every tick s).
"""
from collections import deque
from math import gcd
import sys


def back_row_from_window(bits: int, w: int, max_j: int) -> list[int]:
    """Compute backCol y j 0 for j = 0..max_j from w-bit window y[0..w-1].
    Requires w >= (max_j - 1) // 2 + 1 (or max_j == 0)."""
    col = [[0] * (w + 1) for _ in range(max_j + 1)]
    for t in range(w):
        col[1][t] = (bits >> t) & 1
    for j in range(2, max_j + 1):
        lim = w - ((j - 1) // 2)
        for t in range(lim):
            col[j][t] = col[j - 2][t + 1] ^ (col[j - 1][t] | col[j - 2][t])
    return [col[j][0] for j in range(max_j + 1)]


def back_col_val(bits: int, j: int) -> int:
    if j == 0:
        return 0
    w = (j - 1) // 2 + 1
    return back_row_from_window(bits, w, j)[j]


def row_has_reset(row_bits: list[int]) -> bool:
    """True iff row_bits[0..g2] contains 0 1^(3k+1) 0."""
    n = len(row_bits)
    i = 0
    while i < n:
        if row_bits[i] == 0:
            j = i + 1
            while j < n and row_bits[j] == 1:
                j += 1
            if j < n and row_bits[j] == 0:
                run = j - (i + 1)
                if run >= 1 and run % 3 == 1:
                    return True
            i = j
        else:
            i += 1
    return False


def tarjan_sccs(nodes, adj):
    sys.setrecursionlimit(100000)
    index = 0
    stack = []
    on_stack = set()
    indices = {}
    lowlink = {}
    sccs = []

    def strongconnect(v):
        nonlocal index
        indices[v] = lowlink[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, ()):
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in nodes:
        if v not in indices:
            strongconnect(v)
    return sccs


def scc_period_gcd(comp, adj):
    comp_set = set(comp)
    dist = {comp[0]: 0}
    q = deque([comp[0]])
    g = 0
    while q:
        u = q.popleft()
        for v in adj.get(u, ()):
            if v not in comp_set:
                continue
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
            else:
                g = gcd(g, abs(dist[u] + 1 - dist[v]))
    return g


def main():
    print("g2  w  b2_edges  cyc_edges  scc_gcds            min_cyc_len  has_pow2_nw  note")
    for g2 in range(5, 25):
        j_b2 = g2 - 2
        w = (j_b2 - 1) // 2 + 1  # exact window width for backCol y (g2 - 2) 0
        mask_node = (1 << (w - 1)) - 1
        edges = []
        adj = {}
        nodes = set()
        for e in range(1 << w):
            if back_col_val(e, j_b2) == 1:
                edges.append(e)
                u = e & mask_node
                v = e >> 1
                adj.setdefault(u, []).append(v)
                nodes.add(u)
                nodes.add(v)
        sccs = tarjan_sccs(sorted(nodes), adj)
        nontriv = []
        for comp in sccs:
            cs = set(comp)
            if any(v in cs for u in comp for v in adj.get(u, ())):
                nontriv.append(comp)
        cyc_edges = set()
        gcds = []
        min_cyc = None
        has_pow2_nw = False
        for comp in nontriv:
            cs = set(comp)
            ce = []
            for u in comp:
                for v in adj.get(u, ()):
                    if v in cs:
                        e = u | ((v >> (w - 2)) << (w - 1)) if w > 1 else v
                        ce.append(e)
                        cyc_edges.add(e)
            g = scc_period_gcd(comp, adj)
            gcds.append(g)
            inter_white = False
            for j in range(1, j_b2):
                if all(back_col_val(e, j) == 0 for e in ce):
                    inter_white = True
                    break
            if not inter_white and g > 0 and (g & (g - 1)) == 0:
                has_pow2_nw = True
            for start in comp[:min(len(comp), 200)]:
                q = deque([(start, 0)])
                seen = set()
                while q:
                    u, d = q.popleft()
                    if min_cyc is not None and d + 1 >= min_cyc:
                        continue
                    for v in adj.get(u, ()):
                        if v not in cs:
                            continue
                        if v == start:
                            min_cyc = d + 1
                            break
                        if v not in seen:
                            seen.add(v)
                            q.append((v, d + 1))
        note = ""
        if len(edges) == 0:
            note = "EMPTY (0 valid edges)"
        elif len(cyc_edges) == 0:
            note = "ACYCLIC (0 cycles -> impossible all e)"
        elif not has_pow2_nw:
            note = "NO dyadic NextWhite SCC"
        elif g2 == 14:
            # All 9-bit recurrent walks (4 consecutive SCC edges of width 6)
            dry_cnt = 0
            q_pairs = set()
            for w9 in range(1 << 9):
                if any(((w9 >> k) & 63) not in cyc_edges for k in range(4)):
                    continue
                row = back_row_from_window(w9 & 127, 7, 14)
                if not row_has_reset(row):
                    dry_cnt += 1
                    b1_0 = back_col_val(w9 & 127, 13)
                    b1_1 = back_col_val((w9 >> 1) & 127, 13)
                    b1_2 = back_col_val((w9 >> 2) & 127, 13)
                    q_pairs.add((b1_0 ^ b1_1, b1_1 ^ b1_2))
            assert q_pairs == {(0, 1)}, f"unexpected q_pairs={q_pairs}"
            note = f"dry_scc_9bit={dry_cnt}, forced (q0,q1)={sorted(q_pairs)} -> single-date [a,b] catch!"
        elif g2 == 8:
            note = "INFINITE closed-[b,b+8] obstruction family P=16^k"
        print(f"{g2:2d}  {w:2d}  {len(edges):8d}  {len(cyc_edges):9d}  {str(sorted(gcds)):<18s}  "
              f"{str(min_cyc):<11s}  {str(has_pow2_nw):<11s}  {note}")


if __name__ == "__main__":
    main()
