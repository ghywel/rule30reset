"""Create the last 33 real rows at the four-cell miss. Save east first."""
import sys
n=49170
row=1
rows=[]
D=0
for t in range(n):
    D+=2*row.bit_count()-2*t-1
    if t>=n-33:
        rows.append(bytes(int(i) for i in bin(row)[2:]))
        assert len(rows[-1])==2*t+1
    row=(row<<2)^((row<<1)|row)
assert D==-4
sys.stdout.buffer.write(b''.join(reversed(rows)))
