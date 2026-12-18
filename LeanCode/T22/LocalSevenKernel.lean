import T22.LocalSevenData
import T22.ChartSidePacked
import T22.RankBernNarrow

/-! A whole tensor comparison uses 216 lanes of 256 bits. Each
coordinate factor has only six Bernstein coefficients. Since their
strides are independent, multiplication assembles a complete block. -/
noncomputable section
namespace T22.Seven
open CAP CAP.Enum Price.Chart.Fit

def M := 15000000
def U := 67108864
def D := 1000 * M^5 * 10^8
def bias := 2^255
def full := ones 256 216
def ceilingBits := Nat.mul bias full

structure Ray where
  a : ℕ
  b : ℕ

def ray (w r : Bool) (i : ℕ) : Ray :=
  ⟨Nat.add (Side.start w r) (Nat.mul (5*Side.step w r) i), 5*Side.step w r⟩

def power (s : Ray) (n : ℕ) (i : Fin 6) : ℕ :=
  let a := s.a
  let b := s.b
  let k := i.val
  let j := Nat.choose k 2
  let m := Nat.choose k 3
  let n₄ := Nat.choose k 4
  match n with
  | 0 => 10
  | 1 => 10*a + 2*b*k
  | 2 => 10*a^2 + 4*a*b*k + b^2*j
  | 3 => 10*a^3 + 6*a^2*b*k + 3*a*b^2*j + b^3*m
  | 4 => 10*a^4 + 8*a^3*b*k + 6*a^2*b^2*j + 4*a*b^3*m + 2*b^4*n₄
  | _ => 10*a^5 + 10*a^4*b*k + 10*a^3*b^2*j + 10*a^2*b^3*m + 10*a*b^4*n₄ +
      10*b^5*Nat.choose k 5

def mult (e : Term) : ℤ := e.num * (M^(5-(e.i+e.j+e.k)):ℕ)

def mon (x y z : Ray) (e : Term) (a b c : Fin 6) : ℤ :=
  mult e * (power x e.i a * power y e.j b * power z e.k c : ℕ)

def predicted (x y z : Ray) (l : List Term) (a b c : Fin 6) :=
  (l.map fun e => mon x y z e a b c).sum

def weight (d : Bool) : ℕ := if d then 4 else 1

def amount (d w : Bool) (i j k : ℕ) (a b c : Fin 6) : ℤ :=
  if d then tensor w i j k a b c 0 + 3 * tensor w i j k a b c 2 -
    tensor w i j k a b c 1 - 5500
  else tensor w i j k a b c 0 - 1100

def spread (n : ℕ) (x : Ray) (i : ℕ) :=
  Side.gather n (power x i)

def packed (x y z : Ray) (l : List Term) : ℤ :=
  let r := spread 9216 x
  let s := spread 1536 y
  let t := spread 256 z
  (l.map fun e =>
    mult e * ((Nat.mul (Nat.mul (r e.i) (s e.j)) (t e.k)):ℕ)).sum

def raw (w : Bool) (i j k : ℕ) (r : Fin 12) : ℤ :=
  (T22.RankBern.repack 64 256 8 216 (column w i j k r) : ℤ) -
    (Nat.mul (2^28) full : ℕ)

def target (d w : Bool) (i j k : ℕ) : ℤ :=
  if d then raw w i j k 0 + 3 * raw w i j k 2 - raw w i j k 1 - (Nat.mul 5500 full:ℕ)
  else raw w i j k 0 - (Nat.mul 1100 full:ℕ)

def code (d w : Bool) (l : List Term) (i j k : ℕ) : ℤ :=
  ceilingBits + (D:ℤ) * target d w i j k -
    ((weight d:ℤ)*U) * packed (ray w false i) (ray false w j) (ray false w k) l

def check (d w : Bool) (l : List Term) (i j k : ℕ) :=
  Nat.beq (Nat.land (code d w l i j k).toNat ceilingBits) ceilingBits

def row (d w : Bool) (l : List Term) (i : ℕ) :=
  allBelow (fun j => allBelow (check d w l i j) (count false w)) (count false w)

def legal (l : List Term) :=
  (l.all fun t => Nat.ble (t.i+t.j+t.k) 5) &&
  Nat.ble ((l.map fun t => t.num.natAbs).sum) (2^60)

def band (w r : Bool) (i : ℕ) :=
  ∀ n : Fin 6, ∀ j : Fin 6, power (ray w r i) n.val j ≤ 10*M^n.val

instance (w r : Bool) (i : ℕ) : Decidable (band w r i) := by unfold band; infer_instance

end T22.Seven
