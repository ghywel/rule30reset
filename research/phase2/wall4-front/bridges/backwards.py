"""Right endpoint constraints on one or two uncaught ticks. Run with python3 -B."""
from collections import Counter
import re

RESET = re.compile('01(?:111)*0')


def columns(word, n):
    """P_j(t)=wheel B-j. Bit 0 is time 0. At j>=1, n-(j-1)//2 bits are valid."""
    a, b = 0, word
    yield a
    for _ in range(2*n):
        yield b
        a, b = b, (a >> 1) ^ (a | b)


def readout(x, n):
    return ''.join(str(c & 1) for c in columns(x, n))


def valid(row, pair):
    if RESET.search(row):
        return False
    if not pair:
        return True
    # Compute the second row directly from the first.
    second = '0' + ''.join(str(int(row[i+2]) ^ (int(row[i+1]) | int(row[i])))
                            for i in range(1, len(row)-2))
    return not RESET.search(second)


def forward_check(word, n):
    """Future cone from the first determined row."""
    row = list(map(int, readout(word, n)))
    for i in range(n):
        assert row[:3] == [0, (word >> i) & 1, (word >> i) & 1]
        row = [row[j+2] ^ (row[j+1] | row[j]) for j in range(len(row)-2)]


def paired_grammar(row):
    # Row from B toward A, allow unfinished final runs/gaps.
    if not row.startswith('011'):
        return False
    runs = row[1:].split('00')
    return all(r and '0' not in r and len(r)%3 != 1 for r in runs[:-1]) and (
        '0' not in runs[-1] or (runs[-1].endswith('0') and
        '0' not in runs[-1][:-1] and len(runs[-1]) >= 3 and len(runs[-1])%3 != 2))


def check():
    for n in range(1, 12):
        for x in range(1 << n):
            forward_check(x,n)
            row = readout(x,n)
            if x&1 and valid(row, True):
                # Check only gaps that are bounded on both sides. The western
                # boundary can truncate a white gap or its last black run.
                for match in re.finditer('11(0+)(?=11)', row):
                    assert len(match[1])==2, (x,n,row)
                if row.endswith('11'):
                    assert paired_grammar(row), (x,n,row)
            if valid(row,False):
                for r in range(1,n):
                    if ((x ^ (x>>r)) & 1):
                        assert (r & 1) == (x & 1)
                        break
    print("Forward check and grammar through 11 source bits")


def tree(pair, bound, cap):
    live = [1] if pair else [0,1]
    for n in range(2,bound+1):
        nxt = []
        for x in live:
            for w in (x, x+(1<<(n-1))):
                row=readout(w,n)
                if valid(row,pair) and (not pair or paired_grammar(row)):
                    nxt.append(w)
        live=nxt
        if n<=20 or n%8==0 or not live or len(live)>cap:
            print("two" if pair else "one",n,len(live),
                  "first bits",Counter(x&3 for x in live),flush=True)
        if not live or len(live)>cap:
            break
    if pair:
        for x in live[:12]:
            print("source",format(x,'0%db'%n)[::-1][:72], readout(x,n)[:100])


if __name__=='__main__':
    check()
    tree(False,40,20000)
    tree(True,256,5000)
