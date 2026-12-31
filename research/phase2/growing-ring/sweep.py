from fractions import Fraction
import subprocess,sys
for w in range(5,int(sys.argv[1])+1):
    f=Fraction(5)
    for _ in range(50):
        answer=subprocess.check_output(['./front',str(w),str(f.numerator),str(f.denominator)],text=True)
        h=answer.splitlines()[0].split()
        if h[1]=='cycle':
            f=Fraction(int(h[2]),int(h[3]))
            cycle=answer.splitlines()[1].strip()
        else:
            print(answer.strip(),cycle,flush=True)
            break
