# Usage: ./leaves 1015809 > leaves.txt; python3 pack.py; python3 build.py 0 Rule30BlackAncestorCensus.lean
import pickle,sys
K,H,S=pickle.load(open('pack.pkl','rb')); Q=192;G=193
lanes=lambda f: sum(f(i)<<(G*i) for i in range(K))
FULL=lanes(lambda i:(1<<Q)-1); LOW=lanes(lambda i:1); GUARD=lanes(lambda i:1<<Q)
m='\n'.join(f'def {n} : Nat := {hex(v)}' for n,v in (('FULL',FULL),('LOW',LOW),('HIGH',FULL^LOW),('GUARD',GUARD)))
b=open('census_body.lean').read().replace('MASKS',m).replace('Rule30JenRL','Rule30Realization.rule_left _ _ _')
S=S[::-1]; N=int(sys.argv[1]) or len(S)-1
t='\n/-! ## The census -/\n\n'
for i in range(N+1): t+=f'private def w{i} : Nat := {hex(S[i])}\n'
t+='\n'
for i in range(N): t+=f'private theorem c{i} : Nat.beq (run 15 w{i+1}) w{i}=true := by decide +kernel\n'
t+='\nprivate theorem u0 : Upto 0 w0 := first (by decide +kernel)\n'
for i in range(N): t+=f'private theorem u{i+1} : Upto {i+1} w{i+1} := extend u{i} (by decide +kernel) c{i}\n'
D=1+32768*N
t+=f'''
/-- **Every ancestor of the all-black row at depths 1 to {D:,} repeats every 192 cells.** -/
theorem black_ancestor_period {{z : Int → Bool}} {{h : Nat}} (pos : 1 ≤ h) (deep : h ≤ {D})
    (black : evol z h=(fun _ => true)) : Period z 192 := by
  obtain ⟨W,H⟩ := u{N}.1 h pos deep
  obtain ⟨i,_,s,e⟩ := H z black
  intro q
  rw [e,e,show q+((192:Nat):Int)+s=q+s+((192:Nat):Int) by omega]
  exact cell_period W i _
'''
open(sys.argv[2],'w').write(b+t+'\nend Ruliology.CellularAutomata.Rule30BlackAncestorCensus\nend\n')
