from fractions import Fraction
import subprocess,sys
for flag in [['max'],[]]:
    for w in range(10,int(sys.argv[1])+1):
        f=Fraction(1 if flag else 7)
        cycle=''
        for _ in range(100):
            answer=subprocess.check_output(['./upper',str(w),str(f.numerator),str(f.denominator)]+flag,text=True)
            h=answer.splitlines()[0].split()
            if h[1]=='cycle':
                f=Fraction(int(h[2]),int(h[3]))
                cycle=answer.splitlines()[1].strip()
            else:
                print(answer.strip(),cycle,flush=True)
                break
