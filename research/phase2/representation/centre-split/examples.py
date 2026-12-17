"""R237. Finite single-seed witnesses for the code and the four-row test."""
import json

assert __debug__


def strand(z, h):
    return ''.join(str((z >> j) & 1) for j in range(h))


def split(a, b):
    return next(i for i,(x,y) in enumerate(zip(a,b)) if x != y)


def sample(n):
    x = 1
    west, centre = [], []
    for t in range(n+12):
        z = x >> t
        west.append(strand(z >> 1,19))
        centre.append(str(z & 1))
        x ^= (x << 1) | (x << 2)
    return west[:n], ''.join(centre)


def four(west, d):
    # The last row is the reference. Keep the earliest witness of each prefix.
    rows = [{}, {}, {}]
    depths = [d,d+2,d+4]
    for t,w in enumerate(west):
        for i,k in enumerate(depths):
            rows[i].setdefault(w[:k+1], t)
    found = []
    for v,w in enumerate(west):
        t = [rows[i].get(w[:k]+str(1-int(w[k]))) for i,k in enumerate(depths)]
        if None not in t:
            assert [split(west[s], w) for s in t] == depths
            found.append(t+[v])
    if not found:
        return dict(matches=0)
    ages = min(found,key=lambda a:(max(a),a))
    return dict(matches=len(found),earliest_finish=max(ages),ages=ages,words=[west[i] for i in ages])


def code(west, centre):
    table = {}
    for t,w in enumerate(west):
        if w.startswith('101010101'):
            extension = w[9:12]
            word = centre[t+10:t+13]
            assert centre[t+9] == '0'
            age,val = table.setdefault(extension,[t,word])
            assert word == val
    assert len({word for _,word in table.values()}) == len(table)
    return table


def replay(west, centre, ages):
    # Independent scalar rule on each small initial cone in time, using
    # the minterm form on the complete packed row for all preceding ages.
    from replay import evolve
    x = 1
    for t in range(max(ages)+1):
        if t in ages:
            assert west[t] == strand(x >> (t+1),19)
            r = [int((x >> (t-i)) & 1) if t >= i else 0 for i in range(-12,13)]
            for j in range(13):
                assert str(r[12-j]) == centre[t+j]
                r = [int(4*a+2*b+c in (1,2,3,4)) for a,b,c in zip(r,r[1:],r[2:])]
        x = evolve(x)


if __name__ == '__main__':
    west,centre = sample(65536)
    a = four(west,14)
    b = code(west,centre)
    replay(west,centre,set(a.get('ages',[])) | {t for t,_ in b.values()})
    print(json.dumps(dict(four=a,code=b),indent=2,sort_keys=True))
