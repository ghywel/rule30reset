"""Independent checks on selected seed dates. Use Python 3 with assertions."""
from itertools import product
from resolved import seed

def trace(n):
    # Positions -t through t in increasing order of bit index.
    a = 1
    S = []
    for t in range(n+1):
        w = (a << 1) >> t & 1
        c = a >> t & 1
        e = a >> (t+1) & 1
        if t:
            assert c == S[-1][1] ^ (S[-1][0] | S[-1][2])
        S.append((c,w,e))
        a = (a << 2) ^ ((a << 1) | a)
    return S

def quartet(S, h):
    # Key = previous h (centre,west) pairs. Require white now.
    k = 0
    mask = (1 << (2*h))-1
    seen = {}
    first = None
    total = 0
    for t,(c,w,e) in enumerate(S):
        if t >= h and not c:
            group = seen.setdefault(k, {})
            if len(group) < 4:
                group.setdefault(2*w+e,t)
                if len(group) == 4:
                    total += 1
                    if first is None:
                        first = [group[i] for i in range(4)]
        k = (4*k+2*c+w) & mask
    if first:
        def key(x):
            return [row[:2] for row in S[x-h:x]]
        for i,t in enumerate(first):
            assert key(t)==key(first[0])
            assert S[t]==(0,i//2,i%2)
            assert S[t+1][0]==(i//2)^(i%2)
    return total,first

def allowed_east(S,t,h):
    # Direct scalar evolution of every possible east prefix, independently
    # of the ternary graph. A black centre masks that date's eastern bit.
    result = set()
    for bits in product((0,1), repeat=h+1):
        for c,_,e in S[t-h:t]:
            if not c and e != bits[0]:
                break
            local = (c,)+bits
            bits = tuple(a^(b|d) for a,b,d in zip(local,local[1:],local[2:]))
        else:
            result.add(bits[0])
    assert S[t][2] in result
    return result

def resolved(S,t,h):
    return S[t][0]==1 or len(allowed_east(S,t,h))==1

def check_loop(S,h,t,u):
    def past(i):
        return [row[:2] for row in S[i-h:i]], S[i][0]
    assert past(t)==past(u)
    assert all(resolved(S,i,h) for i in range(t,u))
    j = 0
    while S[t+j][1]==S[u+j][1] and S[t+j+1][0]==S[u+j+1][0]:
        j+=1
    v = t+j%(u-t)
    w = u+j
    assert past(v)==past(w) and S[v][1]!=S[w][1]
    assert (S[v][0]|S[v][2])==(S[w][0]|S[w][2])
    assert S[v+1][0]!=S[w+1][0]
    print("return",h,t,u,"split",v,w,"next",S[v+1][0],S[w+1][0])

def main():
    S=trace(79239)
    assert [2 if c else e for c,w,e in S]==list(seed(len(S)))
    print("past length, complete contexts through 65535, dates in order 00 01 10 11")
    for h in range(1,16):
        print(h,*quartet(S[:65536],h))
    assert quartet(S[:65536],4)[1]==[87,32,7,69]
    assert quartet(S[:65536],14)==(1,[16337,57184,59353,47412])
    assert not quartet(S[:65536],15)[0]
    check_loop(S,9,24914,24925)
    check_loop(S,10,31100,31112)
    check_loop(S,12,19233,19241)
    assert not resolved(S,79195,12)
    assert all(resolved(S,i,12) for i in range(79196,79238))
    assert not resolved(S,79238,12)
    print("42 resolved dates, both neighbours compulsory, lookback 12")
    print("centre",''.join(str(row[0]) for row in S[79196:79238]))

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Use Python with assertions enabled")
    main()
