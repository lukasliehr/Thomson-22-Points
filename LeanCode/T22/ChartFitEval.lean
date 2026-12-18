import T22.ChartFitPacked

noncomputable section
namespace T22.Price.Chart.Fit.Lift
open MvPolynomial Finset CAP CAP.Bernstein Force.Poly

def point (x y z : ℝ) (i : ℕ) := if i = 0 then x else if i = 1 then y else z
def weights (n : ℕ) (x y z : ℝ) :=
  hwω n (fun i => 1-point x y z i) (point x y z)
def odds (x : ℝ) := x / (1-x)
def raw (d : ℕ) (x y z : ℝ) :=
  Fit.eval x y z fun a b c => (data d a b c : ℝ)

theorem homogeneous {x : ℝ} (hx : 1-x ≠ 0) {n i : ℕ} (hi : i ≤ n) :
    hw n (1-x) x i = (1-x)^n * odds x ^ i :=
  by simpa only [odds,mul_div_cancel₀ x hx] using
    hw_scale n i hi (1-x) (x/(1-x))

theorem homog_sum {n : ℕ} (hn : 5 ≤ n) (d : ℕ) {x y z : ℝ}
    (hx : 1-x ≠ 0) (hy : 1-y ≠ 0) (hz : 1-z ≠ 0) :
    Phi (n+1) (weights n x y z) (digits n d) =
      (1-x)^n * (1-y)^n * (1-z)^n *
        eval₂ (Nat.castRingHom ℝ) ![odds x,odds y,odds z] (poly n d) := by
  rw [Phi_cube,Expr.real_eval _ _ (poly_deg hn d)]
  simp only [digits,mul_sum]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [unpos_digits (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk)]
  simp only [weights,hwω,point,if_true,show ¬(1:ℕ)=0 by decide,show ¬(2:ℕ)=0 by decide,
    show ¬(2:ℕ)=1 by decide,if_false]
  rw [homogeneous hx (Nat.le_of_lt_succ (mem_range.mp hi)),
    homogeneous hy (Nat.le_of_lt_succ (mem_range.mp hj)),
    homogeneous hz (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

theorem basis_norm {n : ℕ} (hn : 5 ≤ n) (a : Fin 6) {x : ℝ} (hx : 1-x ≠ 0) :
    (1-x)^n * (↑(Nat.choose 5 a.val) * odds x ^ a.val * (1+odds x)^(n-5)) = basis x a := by
  have eq : 1+odds x = (1-x)⁻¹ := by unfold odds;field_simp;ring
  have h : a.val ≤ 5 := Nat.le_of_lt_succ a.isLt
  have r : (1-x)^n = (1-x)^a.val * (1-x)^(5-a.val) * (1-x)^(n-5) := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le h,Nat.add_sub_of_le hn]
  rw [eq,r,basis,odds,div_pow,inv_pow]
  field_simp

theorem real_form {n : ℕ} (hn : 5 ≤ n) (d : ℕ) {x y z : ℝ}
    (hx : 1-x ≠ 0) (hy : 1-y ≠ 0) (hz : 1-z ≠ 0) :
    Phi (n+1) (weights n x y z) (digits n d) = raw d x y z := by
  rw [homog_sum hn d hx hy hz]
  change _ * eval₂Hom (Nat.castRingHom ℝ) ![odds x,odds y,odds z] _ = _
  simp only [poly,map_sum,map_mul,axis,map_pow,map_add,map_one,eval₂Hom_C,eval₂Hom_X',
    Nat.coe_castRingHom, raw,Fit.eval,eval₁,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [← basis_norm hn a hx, ← basis_norm hn b hy, ← basis_norm hn c hz]
  simp only [show ![odds x,odds y,odds z] (0:Fin 3) = odds x from rfl,
    show ![odds x,odds y,odds z] (1:Fin 3) = odds y from rfl,
    show ![odds x,odds y,odds z] (2:Fin 3) = odds z from rfl]
  ring

end T22.Price.Chart.Fit.Lift
