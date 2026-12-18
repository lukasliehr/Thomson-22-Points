import T22.LocalEarlyCode

/-! Multiplication by the weak-edge penalty moves Chebyshev
coefficients by one slot in the first variable. We remove only
the last outgoing term so that the width stays 17 on all axes. -/
noncomputable section
namespace T22.EarlyAngle
open CAP.Wsos Finset
open Strong.Model (sumN sumN_eq)

theorem shift (c : ℕ → ℤ) (x : ℝ) :
    (∑ i ∈ range 17, (adjacent c i : ℝ) * tV x i) =
       2*(1-x)*(∑ i ∈ range 17, (c i:ℝ) * tV x i) + (c 16:ℝ)*tV x 17 := by
  have h₁ : (∑ i ∈ range 17, ((if i=0 then 0 else c (i-1):ℤ):ℝ) * tV x i) =
       ∑ i ∈ range 16, (c i:ℝ)*tV x (i+1) := by
    rw [sum_range_succ']
    simp
  have h₂ : (∑ i ∈ range 17, ((if i=1 then c 0 else 0:ℤ):ℝ) * tV x i) =
       (c 0:ℝ)*x := by
    simp [ite_mul,tV]
  have h₃ : (∑ i ∈ range 17, ((if i<16 then c (i+1) else 0:ℤ):ℝ) * tV x i) =
       ∑ i ∈ range 16, (c (i+1):ℝ)*tV x i := by
    rw [sum_range_succ]
    simp only [lt_self_iff_false,if_false,Int.cast_zero,zero_mul,add_zero]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]
  have h₄ := sum_range_succ (fun i => (c i:ℝ)*tV x (i+1)) 16
  rw [sum_range_succ'] at h₄
  have h₅ : 2*x*(∑ i ∈ range 17, (c i:ℝ)*tV x i) =
      (∑ i ∈ range 16, (c (i+1):ℝ)*tV x i) +
      (∑ i ∈ range 16, (c (i+1):ℝ)*tV x (i+2)) + 2*c 0*x := by
    rw [sum_range_succ',mul_add,mul_sum,←sum_add_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) ?_
    · rw [tV]
      ring
    · rw [tV]
      ring
  simp only [adjacent,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_mul,
    mul_assoc (2:ℝ),sum_sub_distrib,←mul_sum,h₁,h₂,h₃]
  rw [show tV x 1 = x from rfl] at h₄
  linarith only [h₄,h₅]

def tail (y z : ℝ) :=
  ∑ j ∈ range 17, ∑ k ∈ range 17, (turn 16 j k:ℝ) * tV y j * tV z k

theorem eval_outer (n : ℕ) (c : Coeff) (x y z : ℝ) :
    eval n c x y z =
      ∑ j ∈ range n, ∑ k ∈ range n,
        (∑ i ∈ range n, (c i j k:ℝ)*tV x i) * tV y j * tV z k := by
  simp only [eval,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem weighted_eq (x y z : ℝ) :
    eval 17 weighted x y z =
      70011 * (2*(1-x)*eval 17 turn x y z + tail y z * tV x 17) := by
  rw [eval_outer,eval_outer]
  have inner (j k : ℕ) : (∑ i ∈ range 17, (weighted i j k:ℝ) * tV x i) =
      70011 * (2*(1-x)*(∑ i ∈ range 17, (turn i j k:ℝ) * tV x i) +
        (turn 16 j k:ℝ)*tV x 17) := by
    simp only [weighted,Int.cast_mul,Int.cast_ofNat,mul_assoc (70011:ℝ),←mul_sum]
    rw [shift]
  have combine (a b c : ℝ) (s t : ℕ → ℝ) :
      a * (b * (∑ i ∈ range 17, s i) + (∑ i ∈ range 17, t i) * c) =
        ∑ i ∈ range 17, a * (b * s i + t i * c) := by
    rw [mul_sum,sum_mul,←sum_add_distrib,mul_sum]
  rw [tail,combine]
  refine sum_congr rfl fun j _ => ?_
  rw [combine]
  refine sum_congr rfl fun k _ => ?_
  rw [inner]
  ring

set_option maxHeartbeats 800000 in
theorem tail_budget :
    sumN (fun j => sumN (fun k => (turn 16 j k).natAbs) 17) 17 ≤ 50000 := by
  decide +kernel

variable {x y z : ℝ}

theorem tail_err (hy : |y| ≤ 1) (hz : |z| ≤ 1) : |tail y z| ≤ 50000 := by
  have estimate (a b : ℝ) (h : |b| ≤ 1) : |a*b| ≤ |a| :=
    (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_one _))
  have hb := tail_budget
  simp only [sumN_eq] at hb
  have he : (∑ j ∈ range 17, ∑ k ∈ range 17, |(turn 16 j k:ℝ)|) ≤ 50000 := by
    have toAbs (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by simp
    simpa only [Nat.cast_sum,Nat.cast_ofNat,toAbs] using (Nat.cast_le (α := ℝ)).mpr hb
  refine le_trans ?_ he
  unfold tail
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ =>
      (estimate _ _ (abs_tV_le hz k)).trans (estimate _ _ (abs_tV_le hy j))))

theorem corrected_eq (x y z : ℝ) :
    corrected x y z = (0.475-x)/0.14*rotation x y z +
      70011 * (tail (Moment.Theta.rim y) (Moment.Theta.rim z) *
        tV (Moment.Theta.weak x) 17) / (2^53*140000) := by
  rw [corrected,weighted_eq,rotation]
  generalize eval _ _ _ _ _ = e
  generalize tV (Moment.Theta.weak x) 17 = t
  generalize tail _ _ = a
  unfold Moment.Theta.weak
  ring

theorem weighted_err (hx : x ∈ Set.Icc (0.334978:ℝ) 0.475)
    (hy : y ∈ Set.Icc (0.515:ℝ) 0.795) (hz : z ∈ Set.Icc (0.515:ℝ) 0.795) :
    |(0.475-x)/0.14*Price.Chart.turn x y z - corrected x y z| ≤ 7502/10^10 := by
  have h₁ : |(0.475-x)/0.14| ≤ 140022/140000 :=
    by norm_num; exact abs_le.mpr ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have h₂ := mul_le_mul h₁ (rotation_err hx hy hz) (abs_nonneg _) (by norm_num)
  have h₃ := mul_le_mul (tail_err (Weak.Model.rim_le hy) (Weak.Model.rim_le hz))
    (abs_tV_le (Weak.Model.weak_le hx) 17) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₂ h₃
  rw [corrected_eq]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₂).1,(abs_le.mp h₃).2],
    by linarith only [(abs_le.mp h₂).2,(abs_le.mp h₃).1]⟩

end T22.EarlyAngle
