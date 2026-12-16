namespace KernelBench

/-- 101 indicators of a 15-bit word at its 13 window starts, by bit operations. -/
def m13 (w : Nat) : Nat := (w &&& ((w >>> 1) ^^^ 32767) &&& (w >>> 2)) % 8192
def norm (w : Nat) : Nat := w % 16384 + 16384 * ((w / 8192 % 2) ||| (w / 16384 % 2))

def predAux (n : Nat) : Nat → Bool → Bool → Nat → Nat
  | 0, _, _, acc => acc
  | k+1, p, q, acc =>
    let c := (n >>> (k+1)) % 2 == 1 ^^ (p || q)
    predAux n k c p (if c then acc ||| (1 <<< k) else acc)
def predW (n c : Nat) : Nat :=
  predAux n 14 (c % 2 == 1) (c / 2 % 2 == 1) (if c % 2 == 1 then 16384 else 0)

def survives : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, x, y =>
    let xs := [predW x 0, predW x 1, predW x 2, predW x 3]
    let ys := [predW y 0, predW y 1, predW y 2, predW y 3]
    xs.any fun p => ys.any fun q => m13 p == m13 q && survives k p q

def pairOk (x y : Nat) : Bool := !(m13 x == m13 y && norm x != norm y) || !survives 5 x y

def rowOk (xs ys : List Nat) : Bool := xs.all fun x => ys.all fun y => pairOk x y

def baseOk (r : Nat) : Bool :=
  let xs := [predW r 0, predW r 1, predW r 2, predW r 3]
  rowOk xs xs && (!(r >>> 13 % 2 == 1) ||
    rowOk xs [predW (r ^^^ 16384) 0, predW (r ^^^ 16384) 1, predW (r ^^^ 16384) 2, predW (r ^^^ 16384) 3])

def allBelow : Nat → Bool
  | 0 => true
  | n+1 => baseOk n && allBelow n

set_option maxRecDepth 100000 in
theorem slice : allBelow 2048 = true := by decide +kernel

end KernelBench
