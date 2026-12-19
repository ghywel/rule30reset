"""Reconstruct the offline two-module experiment in an empty output tree."""
from pathlib import Path
import hashlib,re,sys
src=Path(sys.argv[1])
if not __debug__: raise RuntimeError("run with assertions enabled")
assert hashlib.sha256(src.read_bytes()).hexdigest()=='c682afb13101426934d8c3ffc8007f8d919f30208e82d453c629f83da7080e29'
ls=src.read_text().splitlines()
def seg(a,b):return '\n'.join(ls[a-1:b]).rstrip()+'\n\n'
def part(*s):return ''.join(seg(a,b) for a,b in s)
base=Path('Ruliology/CellularAutomata')
for name in ('Rule30DiagonalReversal','Rule30ReversalLags'):
 if (base/(name+'.lean')).exists(): raise FileExistsError(name)
header='module\n\npublic import Ruliology.CellularAutomata.'
main=header+"""Rule30LateObservation

/-!
# Diagonal reversal and skippable readings in Rule 30

For a freely driven east the exact recovery criterion is self-duality
on realizable white records. For full histories the centre and the
previous eastern readings at white dates decide whether a new report
can be omitted. If the seed centre eventually repeats, every fixed
lossless report stays aperiodic even with arbitrary bits on black and
already determined dates and logarithmically growing lookback.
-/

"""+part((66,130),(174,197),(235,238),(305,428),(445,502),(511,620))+"""
theorem orbitStep {x : Nat → Int → Bool} (hx : Orbit x) (t : Nat) (j : Int) :
    x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)) :=
  congrFun (hx t) j

"""+part((1328,1355),(1365,1438),(198,207))+"""  obtain ⟨i,hi,dep,white,east,west,_⟩ := witnessPatch t u D lt centerEq initial
  exact ⟨i,hi,dep,white,east,west⟩

"""+part((825,881),(1522,1523))
body=part((1546,1614),(1643,1738),(1765,1788),(1795,2048))
body=body.replace('align,align,ends','shiftRecord,shiftRecord,ends')
body=body.replace('fun t j => hz (s+t) j','fun t => hz (s+t)').replace('fun _ _ => rfl','fun _ => rfl')
for h in ('hx','hy','hz','sx','sy'):
 body=body.replace('=> '+h+' t j','=> orbitStep '+h+' t j')
 body=re.sub(r'([\[,] *)'+h+r'(?=[,\]]| i 0)',r'\1orbitStep '+h,body)
body=body.replace('joinOrbit x a n t j','orbitStep (joinOrbit x a n) t j')
body=body.replace('⟨y,orbitStep hy,','⟨y,hy,').replace('⟨z,orbitStep hz,','⟨z,hz,')
main=main.replace('private theorem firstSplit','theorem firstSplit').replace('fun t j => hx (a+t) j','fun t => hx (a+t)').replace('Orbit cell := fun _ _ => rfl','Orbit cell := fun _ => rfl')
main+=body+'end EastSearch\n\n'+seg(1009,1015).replace('private theorem centers','theorem centers')
main+="""/-- Two of the supplied clock starts have the same western prefix. -/
theorem whiteMatch {T p S w : Nat} (per : ∀ t ≥ T, cell (t+p) 0 = cell t 0)
    (hs : T ≤ S) (a : Nat → Nat) :
    ∃ i j, i < j ∧ j ≤ 2^(delayedPrefix S (w+1)).length ∧
      ∀ k < w, cell (S+a i*p+k) (-1) = cell (S+a j*p+k) (-1) := by
"""+seg(1022,1036).replace('Nat.le_trans le (Nat.pow_le_pow_right (by omega) (count S hs mul))','le')
main+="""/-- Only a single matching pair is needed for growing memory. -/
def PrefixPair (T P n K : Nat) : Prop :=
  ∃ a b, a < b ∧ b ≤ K ∧ ∀ k < n, cell (T+a*P+k) (-1) = cell (T+b*P+k) (-1)

"""+seg(2177,2393).replace('Cap T P n K P','PrefixPair T P n K').replace(':= cap T (Nat.le_refl _) (by simp) id',':= cap').replace('  change Match (T+a*P) (T+b*P) n at ini\n','').replace('onePhaseCap (w:=r*P) per','whiteMatch (w:=r*P) per (Nat.le_refl _) id').replace('Full.align,Full.align','shiftRecord,shiftRecord')
main=re.sub(r'\bOrbit\b','Rule30LateObservation.History',main)
lag=header+"""Rule30DiagonalReversal

/-!
# Choosing a reversal lag

Under a centre clock a phase vocabulary bound forces recurrent
reversals at a fixed difference in any prescribed set of offsets.
With a single changing phase every positive period lag works.
-/

"""+part((66,70),(243,254))+"""  obtain ⟨m,n,lt,hn,ini⟩ := whiteMatch (w:=D-1) per hs id
  rw [Nat.sub_add_cancel hd] at hn
  have eq (i : Nat) := centers per hs m n i
"""+part((274,285),(978,995),(1016,1021))+"""  obtain ⟨i,j,h,b,e⟩ := whiteMatch (w:=w) per hs a
  exact ⟨i,j,h,Nat.le_trans b (Nat.pow_le_pow_right (by omega) (count S hs mul)),e⟩

"""+seg(1037,1313).replace('  obtain ⟨i,hi,h,j⟩ := first _ _ _ diff','  rcases firstSplit (S+m*p) (S+n*p) (S+n*p) with h | ⟨i,hi,j,h⟩\n  · exact (diff h).elim')+seg(2393,2393)
for name,text in [('Rule30DiagonalReversal',main),('Rule30ReversalLags',lag)]:
 (base/(name+'.lean')).write_text(re.sub(r'\n{3,}','\n\n',text).strip()+'\n')
