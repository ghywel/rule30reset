"""Check every feasible eight-step joint word, including the one exceptional child.
Pass the seed20.cols path from M305's reproduction. Python 3.9+.
"""
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import sys


def vocabulary():
    # Direct equations on a shrinking eight-cell east cone.
    # Joint word uses C[0..8] and W[0..7]. C[8] does not drive the cone.
    words=set()
    for c in product((0,1),repeat=9):
        cs=bytes(c)
        for east in product((0,1),repeat=8):
            west=[]
            for j in range(8):
                west.append(c[j+1]^(c[j]|east[0]))
                row=(c[j],)+east
                east=tuple(a^(b|d) for a,b,d in zip(row,row[1:],row[2:]))
            words.add((cs,bytes(west)))
    return words


def check(path):
    raw=Path(path).read_bytes()
    assert sha256(raw).hexdigest()=='98267f93a9d563755a800d81c6c64e42fd977013fb293fc32c26c8d0720f7595'
    c=bytes(x-48 for x in raw[0::4])
    w=bytes(x-48 for x in raw[1::4])
    def word(t,k):
        return c[t:t+k+1],w[t:t+k]
    def silent(t,u):
        for i in range(65):
            if c[t+i]!=c[u+i]:return False
            if w[t+i]!=w[u+i]:return c[t+i+1]==c[u+i+1]
        raise AssertionError('insufficient depth')
    possible=vocabulary()
    assert len(possible)==3482
    nxt=dict.fromkeys(possible,0)
    starts=range(1048448)
    for t in starts:
        nxt[word(t,8)]|=1<<c[t+9]
    exception=(bytes(map(int,'110000001')),bytes(map(int,'01000000')))
    assert [(m,b) for m,b in nxt.items() if b!=3]==[(exception,1)]
    visits=[t for t in starts if word(t,8)==exception]
    assert visits==[116623,144122,483745,548034,656617,987945]
    assert all(w[t+8]==1 and c[t+9]==0 for t in visits)
    a,b=visits[:2]
    assert word(a,9)==word(b,9) and c[a+10]!=c[b+10]
    print('3481 immediate forks, one forced black step and a fork')
    print('exceptional visits',visits)

    # Recheck M305's four starts and the four visits to a complete marker.
    group=[116570,277987,260570,404546]
    assert all(silent(t,u) for t,u in combinations(group,2))
    assert len({word(t,13) for t in group})==2
    assert len({word(t,12) for t in group})==1
    anchor=word(group[0],12)
    full=[t for t in starts if word(t,12)==anchor]
    assert len(full)==11 and not all(silent(t,u) for t,u in combinations(full,2))
    print('M305 group belongs to two 13-step words, 12-step word has',len(full),'visits')
    anchor=word(77536,16)
    full=[t for t in starts if word(t,16)==anchor]
    assert full==[77536,262859,615907,634984]
    assert all(silent(t,u) for t,u in combinations(full,2))
    print('whole silent 16-step marker',full)
    data=Path(__file__).with_name('exact.txt').read_text()
    subset=next(line for line in data.splitlines() if line.startswith('silent subset '))
    ts=list(map(int,subset.split()[2:]))
    assert len(set(ts))==len(ts)==56 and all(t in starts for t in ts)
    assert all(silent(t,u) for t,u in combinations(ts,2))
    print('verified all 1540 pairs of the 56-element silent subset')


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions.')
    check(sys.argv[1])
