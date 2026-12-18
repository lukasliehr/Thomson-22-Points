import CAP.Core.Packed
import CAP.Core.Force
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Basic

namespace T22.Strong.Model
open CAP
noncomputable section

structure Tensor where
  degree : ℕ
  bits : ℕ
  data : ℕ

def tri (n : ℕ) := n*(n+1)/2
def tet (n : ℕ) := n*(n+1)*(n+2)/6
def id3 (d i j k : ℕ) := tet (d+1) - tet (d+1-k) + (tri (d+1-k) - tri (d+1-k-j)) + i

def Tensor.coeff (t : Tensor) (i j k : ℕ) : ℤ :=
  (slot t.bits t.data (id3 t.degree i j k):ℤ) - (1 <<< (t.bits-1) : ℕ)

def sumZ (f : ℕ → ℤ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i s => s + f i)

def sumN (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => Nat.add s (f i))

def Tensor.cost (t : Tensor) : ℕ :=
  let m := t.degree + 1
  sumN (fun k => sumN (fun j => sumN (fun i => (t.coeff i j k).natAbs) (m-k-j)) (m-k)) m

def vpair (x : ℤ) : ℕ → ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) (1,x) (fun _ v => (v.2,2*x*v.2-v.1))

def dpair (x : ℤ) : ℕ → ℤ × ℤ :=
  Nat.rec (motive := fun _ => ℤ × ℤ) (0,1) (fun i v =>
    (v.2,2*(vpair x (i+1)).1+2*x*v.2-v.1))

def tv (x : ℤ) (deriv : Bool) (k : ℕ) :=
  if deriv then (dpair x k).1 else (vpair x k).1

def Tensor.calc (t : Tensor) (a : ℕ) (x y z : ℤ) : ℤ :=
  let m := t.degree + 1
  sumZ (fun k => (sumZ (fun j =>
    (sumZ (fun i => t.coeff i j k * tv x (a == 0) i) (m-k-j))
      * tv y (a == 1) j) (m-k)) * tv z (a == 2) k) m

def W := 184
def x0 : ℤ := (1 <<< W : ℕ)
def y0 : ℤ := (1 <<< (35*W) : ℕ)
def z0 : ℤ := (1 <<< (1225*W) : ℕ)
def kCalc (t : Tensor) (a : ℕ) := t.calc a x0 y0 z0

end
end T22.Strong.Model
