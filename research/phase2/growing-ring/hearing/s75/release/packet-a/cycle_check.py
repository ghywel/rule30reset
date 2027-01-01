"""R551. Direct, unpacked check of both recurrent window inclusions in S75."""
def evolve(row):
    return tuple(a ^ (b | c) for a,b,c in zip(row,row[1:],row[2:]))

def verify(word, c, width, start, length):
    m = tuple(int(word[(c+i)%len(word)]) for i in range(len(word)))
    real = tuple(int(word[j%len(word)]) ^ (j==0) for j in range(c+1,c+1+width))
    windows = {real}
    for t in range(start+length):
        if t==start:
            base,cover = m,windows
        new = evolve(m[-1:]+m+m[:1])
        assert all(evolve((m[-1],m[0],w[0]))[0]==new[0] for w in windows)
        windows = {evolve((m[0],)+w+(z,)) for w in windows for z in range(2)}
        m = new
    assert m==base and windows<=cover
    print(word, 'cut', c, 'ticks', start, start+length, 'window counts',len(cover),len(windows))
verify('0111000',-5,13,17,8)
verify('00101011101',-2,20,22,17)
