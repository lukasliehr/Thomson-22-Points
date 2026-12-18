import T22.LocalAngleKernel
import Mathlib.Algebra.Ring.Defs

/-! Clenshaw evaluation at powers of two. A bounded slice is read once
per coefficient row. Integer shifts implement the two recurrences for
a Chebyshev sum and its derivative. -/
namespace T22.Weak.Model
open T22.Strong.Model CAP
noncomputable section

def rowData (t : Tensor) (j k : ℕ) : ℕ :=
  CAP.slot (t.bits * (t.degree+1-k-j))
    (Nat.shiftRight t.data (t.bits * id3 t.degree 0 j k)) 0

def getRow (t : Tensor) (j k i : ℕ) : ℤ :=
  (CAP.slot t.bits (rowData t j k) i : ℤ) - (1 <<< (t.bits-1) : ℕ)

def cost (t : Tensor) : ℕ :=
  let m := t.degree+1
  sumN (fun k => sumN (fun j => sumN (fun i => (getRow t j k i).natAbs) (m-k-j)) (m-k)) m

abbrev Chain := (ℤ × ℤ) × (ℤ × ℤ)

def chain (s : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → Chain :=
  Nat.rec (motive := fun _ => ℕ → Chain) (fun _ => ((0,0),(0,0))) fun _ tail i =>
    let p := tail (Nat.succ i)
    let a := p.1.1
    let b := p.2.1
    ((f i + (a <<< (s+1)) - p.1.2, a), ((a <<< 1) + (b <<< (s+1)) - p.2.2, b))

def evalRow (s : ℕ) (d : Bool) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 =>
    let p := chain s f n 1
    if d then p.1.1 + (p.2.1 <<< s) - p.2.2 else f 0 + (p.1.1 <<< s) - p.1.2

def w := 240
def xk : ℤ := (1 <<< w : ℕ)
def yk : ℤ := (1 <<< (55*w) : ℕ)
def zk : ℤ := (1 <<< (3025*w) : ℕ)

def kronVal (t : Tensor) (a : ℕ) : ℤ :=
  let m := t.degree+1
  evalRow (3025*w) (a==2) (fun k =>
    evalRow (55*w) (a==1) (fun j =>
      evalRow w (a==0) (getRow t j k) (m-k-j)) (m-k)) m

variable {R : Type} [CommRing R]

def ax (x : R) := 809978 + 140022*x
def ay (x : R) := 1310000 + 280000*x
def ds (x y z : R) := 2000000^3 + 2*x*y*z - 2000000*x^2 - 2000000*y^2 - 2000000*z^2
def rs (a x y z u v : R) := ds x y z * v + a * (y*z - 2000000*x) * u
def xs (a u v : R) := 2000000*v + a*u
def ys (a x y z u v : R) := 2000000*(2000000^2-y^2) * v - a * (2000000*z-x*y)*u

end
end T22.Weak.Model
