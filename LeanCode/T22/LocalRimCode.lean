import T22.LocalRimTransfer
import T22.RefTail

/-! The same small circuit exposes its exact polynomial and the
integer entry used to check it at a separating Kronecker point. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker MvPolynomial Finset
open CAP.Wsos (Params tV)
open scoped RealInnerProductSpace

structure Code where
  pack : Params → Entry
  poly : Poly
  models : ∀ P, Models P (pack P) poly

namespace Code
def atV (c : Code) (u : Vector3) := eval u c.poly
def axis (i : Fin 3) : Code := ⟨fun P => Entry.variableAt P i,X i,fun _ => Models.variableAt i⟩
def point (w : ℕ) (i j : Label) (a : Fin 3) : Code :=
  ⟨fun P => product P w i j a,(segment w i j).affine a,fun P => product_eq P w i j a⟩
def rat (n : ℤ) (d : ℕ) : Code :=
  ⟨fun _ => Entry.rat n (max 1 d),C ((n:ℝ)/((max 1 d:ℕ):ℝ)),fun _ =>
    Models.rat _ _ (Nat.le_max_left _ _)⟩
def zero : Code := ⟨fun _ => Entry.integer 0,0,fun _ => Models.zero⟩
def one : Code := ⟨fun _ => Entry.integer 1,1,fun _ => Models.one⟩
instance : Zero Code := ⟨zero⟩
instance : One Code := ⟨one⟩
instance : Add Code := ⟨fun a b =>
  ⟨fun P => (a.pack P).plus (b.pack P),a.poly+b.poly,fun P => (a.models P).plus (b.models P)⟩⟩
instance : Sub Code := ⟨fun a b =>
  ⟨fun P => (a.pack P).minus (b.pack P),a.poly-b.poly,fun P => (a.models P).minus (b.models P)⟩⟩
instance : Mul Code := ⟨fun a b =>
  ⟨fun P => (a.pack P).times (b.pack P),a.poly*b.poly,fun P => (a.models P).times (b.models P)⟩⟩
instance : Pow Code ℕ := ⟨fun a n =>
  ⟨fun P => (a.pack P).power n,a.poly^n,fun P => (a.models P).power n⟩⟩
def cheb (a : Code) (n : ℕ) : Code :=
  ⟨fun P => Kronecker.cheb (a.pack P) n,tV a.poly n,fun P => (a.models P).cheb n⟩
def sum (n : ℕ) (f : ℕ → Code) : Code :=
  ⟨fun P => Entry.total (fun i => (f i).pack P) n,∑ i ∈ range n, (f i).poly,
    fun P => Models.total n (fun i _ => (f i).models P)⟩

variable (a b : Code) (u : Vector3)

@[simp] theorem v_ax (i : Fin 3) : (axis i).atV u = u i := eval_X _
@[simp] theorem v_point (w : ℕ) (i j : Label) (k : Fin 3) :
    (point w i j k).atV u = eval u ((segment w i j).affine k) := rfl
@[simp] theorem v_rat (n : ℤ) (d : ℕ) :
    (rat n d).atV u = (n:ℝ)/((max 1 d:ℕ):ℝ) := eval_C _
theorem v_pos (n : ℤ) {d : ℕ} (h : 0 < d) :
    (rat n d).atV u = (n:ℝ)/(d:ℝ) := by rw [v_rat,max_eq_right h]
@[simp] theorem v_zero : (0:Code).atV u = 0 := map_zero (eval u)
@[simp] theorem v_one : (1:Code).atV u = 1 := map_one (eval u)
@[simp] theorem v_add : (a+b).atV u = a.atV u + b.atV u := map_add (eval u) _ _
@[simp] theorem v_sub : (a-b).atV u = a.atV u - b.atV u := map_sub (eval u) _ _
@[simp] theorem v_mul : (a*b).atV u = a.atV u * b.atV u := map_mul (eval u) _ _
@[simp] theorem v_pow (n : ℕ) : (a^n).atV u = a.atV u ^ n := map_pow (eval u) _ _
@[simp] theorem v_cheb (n : ℕ) : (a.cheb n).atV u = tV (a.atV u) n :=
  CAP.Wsos.map_tV _ _ _
@[simp] theorem v_sum (n : ℕ) (f : ℕ → Code) :
    (sum n f).atV u = ∑ i ∈ range n, (f i).atV u := map_sum (eval u) _ _

def credit (n : ℕ) (x : Code) : Code :=
  sum 5 fun i => rat (Factory.signed 96 n i) (2^48) * x^i

theorem credit_val (n : ℕ) (x : Code) :
    (credit n x).atV u = Transfer.value n (x.atV u) := by
  simp only [credit,v_sum,v_mul,v_pow,v_pos u _ (by decide : 0 < 2^48),
    Nat.cast_pow,Nat.cast_ofNat,Transfer.value]

end Code
end T22.Labelled.Seal.Marked
