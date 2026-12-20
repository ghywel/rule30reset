"""Keep all cells east of -5, make the centre repeat 1101 from tick three."""
def trace(black, limit):
    row = set(black)
    c = ''
    for t in range(limit+1):
        c += str(int(0 in row))
        row = {i for i in range(min(row)-1,max(row)+2)
               if (i-1 in row) ^ (i in row or i+1 in row)}
    return c

black = {0}
actual = trace(black,32)
target = '110'+'1101'*8
print('age   ', '0123456789'*3+'012')
print('seed  ',actual)
print('target',target[:33])
for h in range(1,33):
    if trace(black,h)[h]!=target[h]:
        black.add(-h)
    assert trace(black,h) == target[:h+1]
    if h in (4,5,8,16,32):
        print('through',h,'add',sorted(-j for j in black if j))
