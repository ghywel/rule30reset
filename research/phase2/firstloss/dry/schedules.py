"""Named schedules. Index dates from 0, with date 0 already dry."""
import subprocess,sys
words=['10010001001']+[m*10+'1' for m in ('100','1100000','1001000','1000','10000')]
words+=['11'+'0'*g+'11' for g in range(29)]
p=subprocess.run([sys.argv[1],'500000'],input=''.join(f'{r} {w}\n' for r in (3,6) for w in words),capture_output=True,text=True,check=True)
print('r schedule states_after_last_step last_date peak')
for line in p.stdout.splitlines():
    r,w,*ns=line.split()
    counts=list(map(int,ns))
    print(r,w,counts[-1],len(ns)-1,max(counts))
