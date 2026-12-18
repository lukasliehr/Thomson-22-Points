import T22.LocalBoostProposal
import T22.LocalBoostData

/-!
# Kernel arithmetic for the local matrix

A ball is a midpoint with bias 2^62, radius and accumulated validity flag.
The unit is 2^-48. The two nested loops check that each proposed coefficient
encloses its computed interval, then bound all matrix entries.
-/

namespace T22.Boost
open CAP CAP.Interval
noncomputable section
abbrev Ball := Nat × Nat × Bool
def bias : Nat := 4611686018427387904
def K (n : Nat) : Ball := (Nat.add bias (Nat.shiftLeft n 48), 0, true)
def plus := fadd bias
def minus := fsub bias
def times := fmul 48 bias
def recip := finv 48 bias
def over (x y : Ball) := times x (recip y)
def square (x : Ball) := times x x
def cube (x : Ball) := times (square x) x
def magnitude (x : Ball) : Ball :=
  (Nat.add bias (Nat.add (Nat.sub x.1 bias) (Nat.sub bias x.1)), x.2)
def contain (x y : Ball) : Bool :=
  x.2.2 && Nat.ble (Nat.add x.1 x.2.1) (Nat.add y.1 y.2.1) &&
  Nat.ble (Nat.add y.1 x.2.1) (Nat.add x.1 y.2.1)

def xyz (i k : Nat) : Ball :=
  (slot 64 coordinates (Nat.add (Nat.mul 3 i) k), 1, true)
def prod (i j : Nat) : Ball :=
  plus (plus (times (xyz i 0) (xyz j 0)) (times (xyz i 1) (xyz j 1)))
    (times (xyz i 2) (xyz j 2))
def look (xs i j : Nat) := slot 64 xs (Nat.add (Nat.mul 22 i) j)
def U (i j : Nat) := fsqrt 48 bias (minus (K 2) (times (K 2) (prod i j))) (look witU0 i j)
def bs (f : Nat → Ball) : Nat → Ball :=
  Nat.rec (motive := fun _ => Ball) (K 0) (fun i s => plus s (f i))
def invEntry (r c : Nat) : Ball := (slot 64 invMajor (Nat.add (Nat.mul 66 r) c), 0, true)
def nidx (i k : Nat) := Nat.add (Nat.mul i 3) k
def piece (i j x y : Nat) : Ball :=
  bs (fun k => bs (fun l => times (xyz x k)
    (times (invEntry (nidx i k) (nidx j l)) (xyz y l))) 3) 3
def lever (i j : Nat) :=
  plus (plus (piece i i j j) (piece i j j i)) (plus (piece j i i j) (piece j j i i))
def rad := over (K 21) (K 1000)
def lam := over (K 3) (K 20)
def smallH (t : Bool) (i j : Nat) :=
  if t then
    plus (fsqrt 48 bias (times (times lam (square rad)) (lever i j)) (look witA1 i j))
      (over (square rad) (K 2))
  else
    let a := fsqrt 48 bias (plus (times (K 2) (minus (K 1) (square (prod i j))))
      (square (recip (K 10000)))) (look witA0 i j)
    plus (times rad a)
      (over (times (plus (K 1) (magnitude (prod i j))) (square rad)) (K 2))
def upperV (t : Bool) (i j : Nat) :=
  fsqrt 48 bias (plus (square (U i j)) (times (K 2) (smallH t i j)))
    (look (if t then witV1 else witV0) i j)
def coeffC (t : Bool) (i j : Nat) :=
  let u := U i j
  let v := upperV t i j
  over (times (K 2) (plus (times (K 2) u) v))
    (times (times (cube u) v) (square (plus u v)))
def coeffB (t : Bool) (i j : Nat) :=
  over (times (K 180) (coeffC t i j)) (plus (K 180) (coeffC t i j))
def coeffT (i j : Nat) := recip (times (K 2) (cube (U i j)))
def B (t : Bool) (i j : Nat) : Ball :=
  (look (if t then midB1 else midB0) i j, 131072, true)
def T (i j : Nat) : Ball := (look midT0 i j, 131072, true)
def pairOk (t : Bool) (i j : Nat) : Bool :=
  Nat.beq i j || (contain (coeffB t i j) (B t i j) && contain (coeffT i j) (T i j))

def kr (k l : Nat) (x : Ball) := if Nat.beq k l then x else K 0
def rot (i k j l : Nat) :=
  minus (kr k l (prod i j)) (times (xyz i l) (xyz j k))
def diagTerm (t : Bool) (i k l j : Nat) :=
  if Nat.beq i j then K 0
  else minus (times (times (B t i j) (xyz j k)) (xyz j l))
    (kr k l (times (prod i j) (T i j)))
def margin := recip (K 32768)
def shift (t : Bool) := plus (minus (times (K 90) (square rad)) (if t then K 0 else lam)) margin
def block (t : Bool) (i k j l : Nat) :=
  if Nat.beq i j then
    minus (plus (times (times (K 360) (xyz i k)) (xyz i l)) (bs (diagTerm t i k l) 22))
      (kr k l (shift t))
  else plus (times (times (B t i j) (xyz j k)) (xyz i l)) (kr k l (T i j))
def value (t : Bool) (r c : Nat) := 
  let i := Nat.div r 3
  let k := Nat.mod r 3
  let j := Nat.div c 3
  let l := Nat.mod c 3
  plus (rot i k j l) (block t i k j l)


def offset (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i k => Nat.add k (Nat.sub n i))
def packedEntry (n rows r c : Nat) :=
  slot 100 rows (Nat.add (offset n r) (Nat.sub c r))
def raw (n rows r c : Nat) :=
  if Nat.blt c r then packedEntry n rows c r else packedEntry n rows r c
def factorScale (r c : Nat) := if Nat.beq r c then 524288 else 262144
def target (n rows r c : Nat) : Ball :=
  let f := factorScale r c
  (Nat.add (Nat.sub bias (Nat.mul 2199023255552 f))
    (Nat.mul (raw n rows r c) f), 33554432, true)
def across (r c : Nat) := kr r c (K 1)
def bottom (r c : Nat) := minus (invEntry r c) (kr r c margin)
def coarseOk (r c : Nat) :=
  contain (value false r c) (target 132 rows0 r c) &&
    contain (across r c) (target 132 rows0 r (Nat.add c 66)) &&
    contain (bottom r c) (target 132 rows0 (Nat.add r 66) (Nat.add c 66))
def fineOk (r c : Nat) := contain (value true r c) (target 66 rows1 r c)
def every (f : Nat → Bool) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => b && f i)
def grid (f : Nat → Nat → Bool) (n : Nat) : Bool := every (fun i => every (f i) n) n


end
end T22.Boost
