"""Recurrent components of a Rule 30 strip in which no site repeats white."""

from collections import deque


def graph(width):
    mask = (1 << width) - 1
    successors = []
    predecessors = [[] for _ in range(mask + 1)]
    for row in range(mask + 1):
        targets = set()
        for west in (0, 1):
            for east in (0, 1):
                left = ((row << 1) | west) & mask
                right = (row >> 1) | (east << (width - 1))
                after = left ^ (row | right)
                if (row | after) == mask:
                    targets.add(after)
        successors.append(sorted(targets))
        for after in targets:
            predecessors[after].append(row)
    return successors, predecessors


def components(forward, backward):
    seen = set()
    order = []
    for start in range(len(forward)):
        if start in seen:
            continue
        stack = [(start, False)]
        while stack:
            v, done = stack.pop()
            if done:
                order.append(v)
            elif v not in seen:
                seen.add(v)
                stack.append((v, True))
                stack.extend((s, False) for s in forward[v])
    unseen = set(order)
    while order:
        root = order.pop()
        if root not in unseen:
            continue
        part = {root}
        unseen.remove(root)
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for s in backward[v]:
                if s in unseen:
                    part.add(s)
                    unseen.remove(s)
                    queue.append(s)
        if len(part) > 1 or root in forward[root]:
            yield part


def screen(width):
    forward, backward = graph(width)
    summary = []
    for part in components(forward, backward):
        edges = sum(s in part for v in part for s in forward[v])
        summary.append((len(part), edges))
    print(width, sorted(summary), flush=True)


if __name__ == "__main__":
    for width in range(2, 15):
        screen(width)
