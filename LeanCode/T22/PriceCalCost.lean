import T22.PriceCalWeighted

noncomputable section
namespace T22.Price.Cal
open Rank Finset

def points (z p : Fin 7 → ℤ) (q e : ℤ) : ℤ :=
  Price.score z p q + 3 * 2^16 * e

variable {v : Scalar.Kind} {r : ℝ} {p : J → Fin 7 → ℤ} {q e : J → ℤ}

def Table.basic (T : Table v r p q e) :
    Price.Table (fun i : Fin 7 => i.val+1) r p q :=
  ⟨T.w,T.d,T.c,T.b,T.w_nonneg,T.d_pos,T.den,T.base,T.num,T.base_lo,T.lo,T.hi⟩

theorem total_le (T : Table v r p q e) (z : Fin 7 → ℤ) {m : ℤ}
    (h : ∀ j, m ≤ points z (p j) (q j) (e j)) :
    r * (m:ℝ) ≤
      2^56 - r * (2^26 * ∑ i, 2 * ((z i:ℝ) * leg (i.val+1) (1-r^2/2))) +
        (3*2^16) * (2^40 * (r * Direct.amount v (1-r^2/2))) :=
  let b := fun j => 2^30*(2^26*T.b j) + ∑ i, (z i:ℝ) * (2^26*T.c j i)
  have he (j : J) : (m:ℝ)*T.d j ≤ b j + (3*2^16)*(2^40*T.a j) :=
    have hb : (Price.score z (p j) (q j):ℝ)*T.d j ≤ b j := Price.row_le T.basic z j
    have hc := mul_le_mul_of_nonneg_left (T.extra_lo j) (by norm_num : (0:ℝ) ≤ 3*2^16)
    have hu := mul_le_mul_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr (h j)) (T.d_pos j).le
    by
      simp only [points,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hu
      linarith only [hu,hb,hc]
  have hu : ∑ j, T.w j * b j =
      2^56 - r * (2^26 * ∑ i, 2 * ((z i:ℝ) * leg (i.val+1) (1-r^2/2))) :=
    Price.weighted_sum T.basic z

  calc
    _ = (∑ j, T.w j * T.d j) * (m:ℝ) := congrArg (· * (m:ℝ)) T.den.symm
    _ = ∑ j, T.w j * ((m:ℝ)*T.d j) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j, T.w j * (b j + (3*2^16)*(2^40*T.a j)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j) (T.w_nonneg j)
    _ = _ := by
      simp only [mul_add,sum_add_distrib,hu]
      rw [← T.extra]
      simp only [mul_sum,mul_left_comm]

theorem price_le (T : Table v r p q e) (z : Fin 7 → ℤ) {m : ℤ} (hr : 0 < r)
    (h : ∀ j, m ≤ points z (p j) (q j) (e j)) :
    (m:ℝ)/2^56 ≤ r⁻¹ + 3 * Direct.amount v (1-r^2/2) -
      2 * (∑ i, (z i:ℝ) * leg (i.val+1) (1-r^2/2)) / 2^30 :=
  have ht := total_le T z h
  by
    rw [← mul_sum] at ht
    exact le_of_mul_le_mul_left (by linarith only [ht,mul_inv_cancel₀ hr.ne']) hr

end T22.Price.Cal

