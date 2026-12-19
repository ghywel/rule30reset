"""One representative per primitive cyclic orbit, keeping complements separate."""
import sys

def necklaces(n):
    bits = [0]*(n+1)
    def visit(t, h):
        if t>n:
            if h==n:
                yield ''.join(map(str,bits[1:]))
            return
        bits[t] = bits[t-h]
        yield from visit(t+1,h)
        if not bits[t-h]:
            bits[t] = 1
            yield from visit(t+1,t)
    yield from visit(1,1)

def pairs():
    for b,cap in enumerate((8,7,14,6,7,13,11,15),1):
        for q in range(1,cap+1):
            yield '0'*q+'1'*b

if __name__=='__main__':
    if sys.argv[1]=='pairs':
        print(*pairs(),sep='\n')
    else:
        for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
            print(*necklaces(n),sep='\n')
