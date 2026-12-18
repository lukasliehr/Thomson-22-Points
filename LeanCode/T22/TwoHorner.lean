import T22.TwoProgram
import CAP.Core.PackedLinSound

/-! Convert already checked monomial data into a small Horner expression.
Finish each row before touching the next. A zero leading layer is dropped
so that the degree check sees the actual degree of the sine term. -/
noncomputable section
namespace T22.Two.ChartCode
open Force.Poly CAP CAP.Bernstein Finset
open ForceCross (R)

def step (x e r : Expr) :=
  match r with
  | .lit 0 => e
  | b => e + x*b

theorem step_val (u e r : Expr) (x y z : ℝ) :
    (step u e r).value x y z = e.value x y z + (u.value x y z)*(r.value x y z) := by
  cases r with
  | lit a => cases a <;> simp [step, Expr.v_lit,Expr.v_add,Expr.v_mul]
  | _ => simp [step,Expr.v_add,Expr.v_mul]

def nest (v : Expr) (g : ℕ → Expr) : ℕ → Expr
  | 0 => .lit 0
  | n+1 => step v (g 0) (nest v (fun i => g (i+1)) n)

theorem nest_val (v : Expr) (g : ℕ → Expr) (x y z : ℝ) (n : ℕ) :
    (nest v g n).value x y z = ∑ i ∈ range n, (g i).value x y z*(v.value x y z)^i := by
  induction n generalizing g with
  | zero => simp [nest,Expr.v_lit]
  | succ n ih =>
    rw [nest,step_val,ih,sum_range_succ',mul_sum,pow_zero,mul_one,add_comm]
    exact congrArg (· + _) (sum_congr rfl fun i _ => by rw [pow_succ]; ring)

def cell (b w : ℕ) : Expr :=
  if Nat.beq b w then .lit 0 else (Expr.lit w) - (Expr.lit b)

theorem cell_val (b w : ℕ) (x y z : ℝ) :
    (cell b w).value x y z = (w:ℝ) - b := by
  by_cases he : Nat.beq b w = true
  · obtain rfl := Nat.eq_of_beq_eq_true he
    simp [cell, Nat.beq_refl, Expr.v_lit]
  · rw [cell,if_neg he]
    change (Expr.lit w + -(Expr.lit b)).value x y z = _
    rw [Expr.v_add,Expr.v_neg,Expr.v_lit,Expr.v_lit,sub_eq_add_neg]

def fromCube (P : Params) (d : ℕ) : Expr :=
  let W := P.V
  let m := P.n+1
  let b := Nat.shiftLeft 1 (P.aH-1)
  nest (.var 2) (fun k => frcN (slot (W*m*m) d k) fun s =>
    nest (.var 1) (fun j => frcN (slot (W*m) s j) fun r =>
      nest (.var 0) (fun i => frcN (slot W r i) fun w => cell b w) m) m) m

theorem fromCube_val (P : Params) (d : ℕ) (x y z : ℝ) :
    (fromCube P d).value x y z = pEval P d x y z := by
  have f {α : Type} (x : ℕ) (h : ℕ → α) : frcN x h = h x := rfl
  simp only [fromCube,f,nest_val,Expr.v_var,cell_val,pEval,coef,show ∀ i, Nat.shiftLeft 1 i = 2^i from Nat.one_shiftLeft,
    Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,sum_mul]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [slot_row _ _ _ _ _ (mem_range.mp hj),slot_row _ _ _ _ _ (mem_range.mp hi)]
  rw [show (k*(P.n+1)+j)*(P.n+1)+i = i+(P.n+1)*(j+(P.n+1)*k) by ring]
  rfl

def read (P : Params) (d h : ℕ) : R := R.divide ⟨fromCube P d,1,by decide⟩ h

theorem read_val (P : Params) (d : ℕ) {h : ℕ} (hh : 0 < h) (x y z : ℝ) :
    (read P d h).val x y z = pEval P d x y z / (h : ℝ) := by
  rw [read,R.val_div _ h hh]
  simp only [R.val, fromCube_val, Nat.cast_one, div_one]

end T22.Two.ChartCode
