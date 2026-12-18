import T22.LocalAngleKernel
import T22.LocalAngleModel

/-! Chebyshev series and partial derivatives as ring operations. -/
namespace T22.Strong.Model
open Finset CAP.Wsos
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S]

def dt (x : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n+2 => 2 * tV x (n+1) + 2*x*dt x (n+1) - dt x n

def basis (x : R) (active : Bool) (n : ℕ) : R := if active then dt x n else tV x n

def Tensor.val (t : Tensor) (a : ℕ) (x y z : R) :=
  let m := t.degree + 1
  ∑ k ∈ range m, (∑ j ∈ range (m-k),
    (∑ i ∈ range (m-k-j), (t.coeff i j k:R) * basis x (a == 0) i)
      * basis y (a == 1) j) * basis z (a == 2) k

theorem vpair_eq (x : ℤ) : ∀ n : ℕ, vpair x n = (tV x n,tV x (n+1))
 | 0 => rfl
 | n+1 => by
    change ((vpair x n).2,2*x*(vpair x n).2-(vpair x n).1) = _
    rw [vpair_eq x n]
    rfl

theorem dpair_eq (x : ℤ) : ∀ n : ℕ, dpair x n = (dt x n,dt x (n+1))
 | 0 => rfl
 | n+1 => by
    change ((dpair x n).2,2*(vpair x (n+1)).1+2*x*(dpair x n).2-(dpair x n).1) = _
    rw [vpair_eq,dpair_eq x n]
    rfl

theorem tv_eq (x : ℤ) (b : Bool) (n : ℕ) : tv x b n = basis x b n := by
  simp only [tv,vpair_eq,dpair_eq,basis]

theorem sumZ_eq (f : ℕ → ℤ) (n : ℕ) : sumZ f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => exact (congrArg (· + f n) ih).trans (sum_range_succ f n).symm

theorem Tensor.calc_eq (t : Tensor) (a : ℕ) (x y z : ℤ) :
    t.calc a x y z = t.val a x y z := by
  simp only [Tensor.calc,val,tv_eq,sumZ_eq,Int.cast_id]

theorem map_dt (f : R →+* S) (x : R) : ∀ i, f (dt x i) = dt (f x) i
  | 0 => map_zero f
  | 1 => map_one f
  | n+2 => by simp only [dt,map_mul,map_add,map_sub,map_ofNat,map_tV,map_dt f x n,map_dt f x (n+1)]

theorem map_basis (f : R →+* S) (x : R) (b : Bool) (i : ℕ) : f (basis x b i) = basis (f x) b i :=
  by cases b <;> simp [basis,map_tV,map_dt]

theorem Tensor.map_val (f : R →+* S) (t : Tensor) (a : ℕ) (x y z : R) :
    f (t.val a x y z) = t.val a (f x) (f y) (f z) := by
  simp only [val,map_sum,map_mul,map_intCast,map_basis]

def aff (x : R) := 127 + 32*x
def disc (x y z : R) := 200^3 + 2*x*y*z - 200*x^2 - 200*y^2 - 200*z^2
def gap (x y z : R) := y*z - 200*x
def dEq (x y z U V : R) := 25 * disc x y z * V + 800 * gap x y z * U
def xEq (U V : R) := 25 * V + 4 * U
def yEq (x y z U V : R) := 25*(200^2-y^2) * V - 4*(200*z-x*y)*U

theorem map_dEq (f : R →+* S) (x y z U V : R) :
    f (dEq x y z U V) = dEq (f x) (f y) (f z) (f U) (f V) := by
  simp [dEq,disc,gap,map_ofNat]

theorem map_aff (f : R →+* S) (x : R) : f (aff x) = aff (f x) := by simp [aff,map_ofNat]

theorem map_xEq (f : R →+* S) (U V : R) : f (xEq U V) = xEq (f U) (f V) :=
  by simp [xEq,map_ofNat]

theorem map_yEq (f : R →+* S) (x y z U V : R) :
    f (yEq x y z U V) = yEq (f x) (f y) (f z) (f U) (f V) := by simp [yEq,map_ofNat]

def rawModel (x y z : R) :=
  ∑ i ∈ range 11, ∑ j ∈ range 11, ∑ k ∈ range 11,
    (num i j k:R) * tV x i * tV y j * tV z k

def rawCalc (x y z : ℤ) :=
  sumZ (fun k => (sumZ (fun j => (sumZ (fun i => num i j k * tv x false i) 11)
    * tv y false j) 11) * tv z false k) 11

theorem rawCalc_eq (x y z : ℤ) : rawCalc x y z = rawModel x y z := by
  simp only [rawCalc,rawModel,sumZ_eq,tv_eq,basis,Bool.false_eq_true,if_false,sum_mul,Int.cast_id]
  rw [sum_comm]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

theorem map_raw (f : R →+* S) (x y z : R) :
    f (rawModel x y z) = rawModel (f x) (f y) (f z) :=
  by simp only [rawModel,map_sum,map_mul,map_tV,map_intCast]

end
end T22.Strong.Model
