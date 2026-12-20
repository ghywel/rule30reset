"""Re-run the last eleven-step candidates without the depth-13 limit.
Assumes cover.txt and the unmodified seed file checked by ten.sh.
"""
from pathlib import Path
import sys


def launches(symbols, extra):
    # Before the last C reading the earlier symbols already specify their driver.
    # For extra further emissions retain all possible extra live east bits.
    states=set()
    for row in range(1<<(len(symbols)+extra)):
        x=row
        for s in symbols:
            if s!=2 and x&1!=s:
                break
            x=((x<<1)|(s==2))^(x|(x>>1))
        else:
            states.add(x&((1<<extra)-1))
    return states


def solve(visits, east, depth, path=''):
    # A terminal singleton can copy itself as long as data last. If zero,
    # no further observed continuation constrains this path.
    if len(visits)<2:
        return ('escape',path,visits)
    if depth==0:
        raise AssertionError('raise lookahead')
    i=11+len(path)
    assert all(t+i+1<len(c) for t in visits)
    assert len({c[t+i] for t in visits})==1 and east
    if len({c[t+i+1] for t in visits})>1:
        return ('fork',path,visits)
    current=c[visits[0]+i]-48
    ans=[]
    for y in sorted({current|(x&1) for x in east}):
        symbol=2 if current else y
        next_visits=[t for t in visits if text[t+i]==48+symbol]
        following={((x<<1)|current)^(x|(x>>1)) for x in east if (current|(x&1))==y}
        ans.append(solve(next_visits,following,depth-1,path+str(symbol)))
    # An escape in any branch is sufficient. Every branch was checked.
    return min(ans)


def hits(word,last):
    where=text.find(word)
    dates=[]
    while where>=0:
        if c[where+len(word):where+len(word)+1]==last:
            dates.append(where)
        where=text.find(word,where+1)
    return dates


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    data=Path(sys.argv[1]).read_bytes()
    c=data[::4]
    text=bytes(50 if x==49 else y for x,y in zip(c,data[2::4]))
    records=Path(__file__).with_name('cover.txt').read_text().splitlines()
    todo=[line.split()[2:4] for line in records if 'depth-11 candidate' in line]
    assert len(todo)==17
    allowed=[]
    print('word C11 preimages visits result further_symbols last_group')
    for word,last in todo:
        z=tuple(map(int,word))
        # Count original east launches separately. Each fixes the western
        # half of the block uniquely via the prescribed C and W.
        count=0
        for x in range(1<<11):
            for b in z:
                if b!=2 and x&1!=b:break
                x=((x<<1)|(b==2))^(x|(x>>1))
            else:count+=1
        visits=hits(word.encode(),last.encode())
        state,path,final=solve(visits,launches(z,6),6)
        print(word,last,count,len(visits),state,path or '-',*final)
        if state=='escape':
            assert '0000' in word
            allowed.append((word,last,count))
        else:
            assert (word,path) in [('00000001220','112'),('02202000012','0020')]
            # Both rejections in fact have only one mask at every prior step.
            states=launches(z,len(path))
            for i,sym in enumerate(path):
                b=c[visits[0]+11+i]-48
                assert {(2 if b else x&1) for x in states}=={int(sym)}
                states={((x<<1)|b)^(x|(x>>1)) for x in states}
    assert len(allowed)==15 and sum(x[2] for x in allowed)==29
    print('Unresolved',len(allowed),'spatial rows',sum(x[2] for x in allowed))
    # Does the four-zero pattern persist when the memory is increased?
    assert hits(b'022220211201', b'0')==[2874346]
    print('12-step control 022220211201 0 singleton 2874346')
    assert not hits(b'021112212021', b'0')
