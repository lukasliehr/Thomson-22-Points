import T22.ChartHeightModel
import T22.ChartHeightErrors
import T22.LocalAngleOps

/-! The comparison is integral. Physical products have the common
denominator 10^6. Squaring the numerator of the model costs 2^104,
and a further factor 32 clears all Chebyshev product denominators. -/
noncomputable section
namespace T22.Price.Chart.Fit.Height
open Finset CAP.Wsos
open Strong.Model (tv tv_eq sumZ sumZ_eq sumN)

structure Tensor where
  size : ℕ
  width : ℕ
  rows : List ℕ

def Tensor.coeff (A : Tensor) (i j k : ℕ) : ℤ :=
  (CAP.slot A.width (A.rows.getD k 0) (A.size*j+i) : ℤ) - 2^(A.width-1)

def model (d : Fin 3) : Tensor := ⟨12,56,data d⟩

def error (d : Fin 3) : Tensor := ⟨25,160,![errors0,errors1,errors2] d⟩

def Tensor.cost (A : Tensor) : ℕ :=
  sumN (fun k => sumN (fun j => sumN (fun i =>
    (A.coeff i j k).natAbs) A.size) A.size) A.size

def Tensor.calc (A : Tensor) (x y z : ℤ) : ℤ :=
  sumZ (fun k => (sumZ (fun j => (sumZ (fun i =>
    A.coeff i j k * tv x false i) A.size) * tv y false j) A.size) * tv z false k) A.size

variable {R S : Type} [CommRing R] [CommRing S]

def Tensor.val (A : Tensor) (x y z : R) : R :=
  ∑ k ∈ range A.size, (∑ j ∈ range A.size, (∑ i ∈ range A.size,
    (A.coeff i j k : R) * tV x i) * tV y j) * tV z k

theorem Tensor.calc_eq (A : Tensor) (x y z : ℤ) :
    A.calc x y z = A.val x y z :=
  by simp only [Tensor.calc,val,tv_eq,Strong.Model.basis,Bool.false_eq_true,if_false,sumZ_eq,Int.cast_id]

theorem Tensor.map_val (f : R →+* S) (A : Tensor) (x y z : R) :
    f (A.val x y z) = A.val (f x) (f y) (f z) :=
  by simp only [val,map_sum,map_mul,map_intCast,map_tV]

theorem poly_eq (d : Fin 3) (x y z : ℝ) :
    (model d).val x y z = poly d x y z * 2^52 :=
  have h (i j k : ℕ) : (model d).coeff i j k = num d i j k := rfl
  by rw [poly,div_mul_cancel₀ _ (by norm_num : (2:ℝ)^52 ≠ 0)]
     simp only [Tensor.val,h,show (model d).size=12 from rfl,sum_mul]
     rw [sum_comm]
     exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

def ax (d : Fin 3) (x : R) := if d = 0 then 635000 + 160000*x else 404989 + 70011*x
def byz (d : Fin 3) (x : R) := if d = 0 then 635000 + 160000*x else 655000 + 140000*x
def side (d : Fin 3) (x y : R) := if d = 2 then byz d y else ax d x
def disc (x y z : R) := 1000000^3 + 2*x*y*z - 1000000*x^2 - 1000000*y^2 - 1000000*z^2
def square (d : Fin 3) (x y z m : R) :=
  32 * (1000000 * (1000000^2 - (side d x y)^2) * m^2 -
    2^104 * disc (ax d x) (byz d y) (byz d z))

theorem map_square (f : R →+* S) (d : Fin 3) (x y z m : R) :
    f (square d x y z m) = square d (f x) (f y) (f z) (f m) :=
  by simp only [square,disc,side,ax,byz,apply_ite f,map_mul,map_add,map_sub,map_pow,map_ofNat]

def params : Params := ⟨320,25,625,15625,72,0,0,0,0,0,0,0,0,0,0⟩

def arg0 : ℤ := (1 <<< 320 : ℕ)
def arg1 : ℤ := (1 <<< 8000 : ℕ)
def arg2 : ℤ := (1 <<< 200000 : ℕ)

def ok (d : Fin 3) := square d arg0 arg1 arg2 ((model d).calc arg0 arg1 arg2) =
  (error d).calc arg0 arg1 arg2

instance (d : Fin 3) : Decidable (ok d) := by unfold ok; infer_instance
def floor (d : Fin 3) : ℕ := ![26,22,35] d
def tol (d : Fin 3) : ℕ := ![800,1100,1150] d

def checks (d : Fin 3) :=
  let a := model d
  let r := error d
  a.cost ≤ 2^54 ∧ r.cost ≤ 2^151 ∧
  (floor d : ℤ)*2^52 ≤ 100 * (2 * a.coeff 0 0 0 - a.cost) ∧
  10^9 * r.cost ≤ tol d * 32 * 2^104 * 1000000^3

instance (d : Fin 3) : Decidable (checks d) := by unfold checks; infer_instance
end T22.Price.Chart.Fit.Height
