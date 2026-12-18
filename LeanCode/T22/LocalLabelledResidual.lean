import Mathlib.Algebra.MvPolynomial.Eval
import T22.Basic
import CAP.Wsos.Cheb

/-! A polynomial witness for the Chebyshev remainder test. Positions 0, 1, 2
are the three tensor axes. A one-variable certificate uses only the first
axis. The low and high weights and the determinant may vanish. -/
noncomputable section
namespace T22.Labelled
open MvPolynomial Finset
open CAP.Wsos (tV map_tV abs_tV_le)

abbrev Poly := MvPolynomial (Fin 3) ℝ
abbrev Vector3 := Fin 3 → ℝ

def Cube (x : Vector3) : Prop := ∀ a, |x a| ≤ 1

def tensor (k : Fin 3 → ℕ) : Poly :=
  tV (X 0) (k 0) * tV (X 1) (k 1) * tV (X 2) (k 2)

theorem tensor_abs {x : Vector3} (hx : Cube x) (k : Fin 3 → ℕ) :
    |eval x (tensor k)| ≤ 1 :=
  have h₀ := abs_tV_le (hx 0) (k 0)
  have h₁ := abs_tV_le (hx 1) (k 1)
  have h₂ := abs_tV_le (hx 2) (k 2)
  have h₃ := mul_le_mul h₀ h₁ (abs_nonneg _) zero_le_one
  have h₄ := mul_le_mul h₃ h₂ (abs_nonneg _) (by norm_num)
  by simpa only [tensor, map_mul, map_tV, eval_X, abs_mul, one_mul] using h₄

/-- Keeping the constant separate avoids charging it an absolute-value loss. -/
structure Remainder where
  c : ℝ
  n : ℕ
  powers : Fin n → Fin 3 → ℕ
  coeff : Fin n → ℝ

def Remainder.poly (r : Remainder) : Poly :=
  C r.c + ∑ a, C (r.coeff a) * tensor (r.powers a)
def Remainder.floor (r : Remainder) := r.c - ∑ a, |r.coeff a|

theorem Remainder.bound (r : Remainder) {x : Vector3} (hx : Cube x) :
    r.floor ≤ eval x r.poly :=
  have h (a : Fin r.n) :
      -|r.coeff a| ≤ r.coeff a * eval x (tensor (r.powers a)) :=
    have hm : |r.coeff a * eval x (tensor (r.powers a))| ≤ |r.coeff a| :=
      (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left
        (tensor_abs hx _) (abs_nonneg _)).trans_eq (mul_one _))
    (abs_le.mp hm).1
  have hs := add_le_add_right (sum_le_sum (s := univ) fun a _ => h a) r.c
  by simpa only [Remainder.floor,Remainder.poly,map_add,eval_C,map_sum,map_mul,sum_neg_distrib,
    sub_eq_add_neg,add_comm] using hs

inductive Weight where
  | one
  | lo (axis : Fin 3)
  | hi (axis : Fin 3)
  | det

def Weight.poly (d : Poly) : Weight → Poly
  | .one => 1
  | .lo a => 1 + X a
  | .hi a => 1 - X a
  | .det => d

theorem Weight.nonneg {d : Poly} {x : Vector3} (hx : Cube x)
    (hd : 0 ≤ eval x d) : ∀ w, 0 ≤ eval x (Weight.poly d w)
  | .one => by simp [Weight.poly]
  | .lo a => by simpa only [Weight.poly,map_add,map_one,eval_X] using ((neg_le_iff_add_nonneg.mp (abs_le.mp (hx a)).1).trans_eq (add_comm _ _))
  | .hi a => by simpa only [Weight.poly,map_sub,map_one,eval_X] using (sub_nonneg.mpr (abs_le.mp (hx a)).2)
  | .det => hd

/-- Every column of every block contributes one weighted square. -/
structure Witness where
  n : ℕ
  weight : Fin n → Weight
  column : Fin n → Poly
  tail : Remainder

def Witness.expand (W : Witness) (d : Poly) : Poly :=
  W.tail.poly + ∑ a, Weight.poly d (W.weight a) * W.column a ^ 2

theorem Witness.bound (W : Witness) {x : Vector3} (hx : Cube x)
    {d : Poly} (hd : 0 ≤ eval x d) {p : Poly} (he : p = W.expand d) :
    W.tail.floor ≤ eval x p :=
  have h : 0 ≤ ∑ a, eval x (Weight.poly d (W.weight a)) * (eval x (W.column a))^2 :=
    sum_nonneg fun _ _ => mul_nonneg (Weight.nonneg hx hd _) (sq_nonneg _)
  (W.tail.bound hx).trans ((le_add_of_nonneg_right h).trans_eq
    (by simp only [he, Witness.expand, map_add, map_sum, map_mul, map_pow]))

end T22.Labelled
