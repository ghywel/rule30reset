"""R224. Equal inputs after the first flip, all lengths to the nine-map bound."""
from functools import lru_cache


def check(n):
    def go(s, x):
        a,b = s
        w = 0
        for t in range(n):
            w |= x << t
            x ^= ((a|b) >> t) & 1
        return (b,w), w & ~b & a

    # By 2n sites beyond the mismatch even the last mask ends.
    @lru_cache(None)
    def equal(s, u, remaining):
        if not remaining:
            return ""
        for x in (0,1):
            t,m = go(s,x)
            v,l = go(u,x)
            if m == l:
                rest = equal(t,v,remaining-1)
                if rest is not None:
                    return rest + str(x)
        return None

    todo = [(0,0)]
    prefix = {(0,0): ""}
    for s in todo:
        (a,m),(b,l) = go(s,0),go(s,1)
        if m == l:
            word = equal(a,b,2*n)
            if word is not None:
                u,v = (int(word + x + prefix[s],2) for x in "01")
                print(n, "same masks", u, v, "flip at", len(prefix[s]))
                return False
        for x,t in enumerate((a,b)):
            if t not in prefix:
                prefix[t] = str(x) + prefix[s]
                todo.append(t)
    print(n, "separates all single flips", len(todo), "common states")
    return True


if __name__ == "__main__":
    for ticks in range(6,10):
        if check(ticks):
            break
