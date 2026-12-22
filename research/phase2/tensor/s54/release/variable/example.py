"""The same seven ticks from the centre and the observed pair, Q=2 and L=3."""
sites = {0}
trace = []
for t in range(64):
    trace.append(2 if 0 in sites else int(1 in sites))
    sites = {i for i in range(-t-1, t+2)
             if (30 >> (4*(i-1 in sites)+2*(i in sites)+(i+1 in sites))) & 1}

def least(word):
    return next(p for p in range(1, len(word)+1) if word[p:] == word[:-p])

for name, xs in [('joint', trace), ('centre', [int(i==2) for i in trace])]:
    print(name, ''.join(map(str, xs[54:64])),
          [least(xs[i:i+5]) for i in range(54, 60)])
