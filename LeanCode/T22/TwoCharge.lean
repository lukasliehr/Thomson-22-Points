import T22.TwoSlices

/-! The opening force, the oriented normal force and the unique incidence
charge all have zero total over the 20 remaining labels. -/
noncomputable section
namespace T22.Two
open Real Rank Rank.TripleSum Finset ForceBern CAP.ThreePoint
open Force (others others_card others_swap sum_anchors)
open scoped RealInnerProductSpace
variable {w : Witness} {Y : Config} {i j c : I} {n : V}

def normalTerm (Y : Config) (i j : I) (n : V) (k : I) : ℝ :=
  ⟪n,Y k⟫ * ((‖Y i - Y k‖⁻¹)^3 + (‖Y j - Y k‖⁻¹)^3)

theorem proj_normal (hs : Stationary Y) (hi : ⟪n,Y i⟫ = 0) :
    ∑ k, ⟪n,Y k⟫ * (‖Y i - Y k‖⁻¹)^3 = 0 := by
  simpa only [inner_sum,real_inner_smul_right,inner_sub_right,hi,zero_mul,sub_zero,
    inner_zero_right,mul_comm] using congrArg (fun z : V => ⟪n,z⟫) (hs i)

theorem normal_zero (hs : Stationary Y) (hij : i ≠ j)
    (hi : ⟪n,Y i⟫ = 0) (hj : ⟪n,Y j⟫ = 0) :
    ∑ k ∈ others i j, normalTerm Y i j n k = 0 := by
  simp only [sum_anchors hij,normalTerm,hi,hj,zero_mul,sub_zero,mul_add,sum_add_distrib,
    proj_normal hs hi,proj_normal hs hj,add_zero]

def aperture (t a b : ℝ) :=
  (b-t*a)*f a ^ 3 + (a-t*b)*f b ^ 3 + (1+t)*f t/20

def vertical (a b v : ℝ) := v * (f a ^ 3 + f b ^ 3)

def adjust (w : Witness) (t a b v χ : ℝ) :=
  ((w.opening:ℝ)/2^52) * aperture t a b +
    ((w.normal:ℝ)/2^52 * base w) * vertical a b v +
    ((w.charge:ℝ)/2^52) * (χ - 1/20)

theorem aperture_zero (ha : admissible Y) (hs : Stationary Y) (hij : i ≠ j) :
    ∑ k ∈ others i j, aperture (gram Y i j) (gram Y i k) (gram Y j k) = 0 := by
  have e (k : I) : aperture (gram Y i j) (gram Y i k) (gram Y j k) =
      Force.residual Y i j k + (1+Force.gram Y i j)*‖Y i-Y j‖⁻¹/20 := by
    simp only [aperture,f_eq ha,Force.residual,Force.forceProj,Force.gram_symm Y j i]
    rfl
  simp only [e,sum_add_distrib,sum_const,others_card hij,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [Force.anchor_balance ha hs hij]

theorem vertical_zero (ha : admissible Y) (hs : Stationary Y) (hij : i ≠ j)
    (hi : ⟪n,Y i⟫ = 0) (hj : ⟪n,Y j⟫ = 0) :
    ∑ k ∈ others i j, vertical (gram Y i k) (gram Y j k) (signed Y i j n k) = 0 := by
  simp only [vertical,f_eq ha,signed,mul_assoc,← mul_sum]
  rw [show (∑ k ∈ others i j, ⟪n,Y k⟫ * (‖Y i - Y k‖⁻¹ ^ 3 + ‖Y j - Y k‖⁻¹ ^ 3)) = 0
    from normal_zero hs hij hi hj,mul_zero]

theorem charge_zero (hij : i ≠ j) (hc : c ∈ others i j) :
    ∑ k ∈ others i j, ((if k = c then 1 else 0 : ℝ) - 1/20) = 0 := by
  rw [sum_sub_distrib, sum_ite_eq' (others i j) c, if_pos hc, sum_const,others_card hij]
  norm_num

theorem adjust_zero (w : Witness) (ha : admissible Y) (hs : Stationary Y) (hij : i ≠ j)
    (hi : ⟪n,Y i⟫ = 0) (hj : ⟪n,Y j⟫ = 0) (hc : c ∈ others i j) :
    ∑ k ∈ others i j, adjust w (gram Y i j) (gram Y i k) (gram Y j k)
        (signed Y i j n k) (if k = c then 1 else 0) = 0 := by
  simp only [adjust,sum_add_distrib,← mul_sum,aperture_zero ha hs hij,vertical_zero ha hs hij hi hj,
    charge_zero hij hc,mul_zero,add_zero]

def marked (w : Witness) (t a b v χ : ℝ) :=
  slack w t a b + 1540*τ w/20 + (bonus w t a b v + bonus w t b a v) +
    adjust w t a b v χ

def sumMarked (Y : Config) (i j c : I) (n : V) (w : Witness) : ℝ :=
  ∑ k ∈ others i j, marked w (gram Y i j) (gram Y i k) (gram Y j k)
    (signed Y i j n k) (if k = c then 1 else 0)

end T22.Two
