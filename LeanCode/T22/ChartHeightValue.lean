import T22.ChartHeightIdentity

noncomputable section
namespace T22.Price.Chart.Fit.Height
open Finset
open CAP.Wsos (abs_tV_le tV)
open Strong.Model (sumN_eq)

variable {x y z : ℝ}

theorem Tensor.majorant (A : Tensor) (hA : 0 < A.size)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    2 * (A.coeff 0 0 0 : ℝ) - A.cost ≤ A.val x y z ∧ |A.val x y z| ≤ A.cost :=
  let a := fun i j k => (A.coeff i j k : ℝ) * tV x i * tV y j * tV z k
  let c := fun i j k => |(A.coeff i j k : ℝ)|
  let r := range A.size
  have h (i j k : ℕ) : |a i j k| ≤ c i j k :=
    have u (t v : ℝ) (hv : |v| ≤ 1) : |t*v| ≤ |t| :=
      (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left hv (abs_nonneg t)).trans_eq (mul_one _))
    (u _ _ (abs_tV_le hz k)).trans
      ((u _ _ (abs_tV_le hy j)).trans (u _ _ (abs_tV_le hx i)))
  have ha : A.val x y z = ∑ k ∈ r, ∑ j ∈ r, ∑ i ∈ r, a i j k :=
    by simp only [val,r,a,sum_mul]
  have hc : (A.cost:ℝ) = ∑ k ∈ r, ∑ j ∈ r, ∑ i ∈ r, c i j k :=
    by simp only [cost,r,c,sumN_eq,Nat.cast_sum,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have lc (i j k : ℕ) :
      (if k = 0 then if j = 0 then if i = 0 then 2*(A.coeff 0 0 0 : ℝ) else 0 else 0 else 0)
      - c i j k ≤ a i j k :=
    have hl := (abs_le.mp (h i j k)).1
    if he : k = 0 ∧ j = 0 ∧ i = 0 then by
      simp only [a,c,he.1,he.2.1,he.2.2,tV,if_true,mul_one]
      linarith only [le_abs_self (A.coeff 0 0 0 : ℝ)]
    else by split_ifs <;> first | exact (zero_sub _).trans_le hl | tauto
  have lower := sum_le_sum (s := r) fun k _ => sum_le_sum (s := r) fun j _ =>
    sum_le_sum (s := r) fun i _ => lc i j k
  have upper := (abs_sum_le_sum_abs (fun k => ∑ j ∈ r, ∑ i ∈ r, a i j k) r).trans
    (sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i j k)))
  ⟨by simpa only [ha,hc,sum_sub_distrib,← ite_sum_zero,sum_ite_eq',mem_range.mpr hA,if_true,r] using lower,
    by simpa only [ha,hc] using upper⟩

theorem lower (d : Fin 3) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    (floor d : ℝ)/100 ≤ poly d x y z :=
  have he : (floor d : ℝ)*2^52 ≤ 100 *
      (2*((model d).coeff 0 0 0 : ℝ) - (model d).cost) := by exact_mod_cast (size d).2.2.1
  have hl := ((model d).majorant (by decide : 0 < 12) hx hy hz).1
  by rw [poly_eq] at hl; linarith only [he,hl]

theorem residual (d : Fin 3) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |square d x y z (poly d x y z * 2^52)| ≤
      (tol d:ℝ) / 10^9 * (32 * 2^104 * 1000000^3) :=
  have he : (10:ℝ)^9 * (error d).cost ≤ (tol d:ℝ)*32*2^104*1000000^3 :=
    by exact_mod_cast (size d).2.2.2
  have hl := ((error d).majorant (by decide : 0 < 25) hx hy hz).2
  by rw [← poly_eq,identity]; linarith only [he,hl]

end T22.Price.Chart.Fit.Height
