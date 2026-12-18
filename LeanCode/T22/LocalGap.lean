import T22.LocalCert
import T22.LocalSum
import T22.LocalFrame

/-! Growth in the aligned local ball and uniqueness up to congruence. -/
noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace
open Finset

private theorem gauge_zero {X d : Config} (hg : Gauge X d) : rotational X d = 0 :=
  sum_eq_zero fun k _ => sum_eq_zero fun l _ => by simp [hg k l]

private theorem radial_small {X d : Config} (hx : admissible X) (hz : admissible (X+d)) :
    32 * (∑ i, ⟪X i,d i⟫^2) ≤ 8 * (sizeSq d)^2 :=
  have he : ∀ i, ⟪X i,d i⟫ = -‖d i‖^2/2 := fun i => radial (hx.2 i) (hz.2 i)
  have hD : ∀ i, ‖d i‖^2 ≤ sizeSq d := fun i =>
    single_le_sum (f := fun k => ‖d k‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  calc
    _ = ∑ i, 8 * (‖d i‖^2 * ‖d i‖^2) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [he]; ring
    _ ≤ ∑ i, 8 * (‖d i‖^2 * sizeSq d) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD i) (sq_nonneg _)) (by norm_num)
    _ = _ := by rw [← mul_sum, ← sum_mul, sq (sizeSq d)]; rfl

private theorem corrected_identity {X d : Config} (hx : admissible X) (hz : admissible (X+d)) :
    corrected X d = cubic X d + (quadratic X d - quadratic X (tangent X d) -
      quadratic X (liftRadial X (fun i => -‖d i‖^2/2))) :=
  have he : ∀ i, ⟪X i,d i⟫ = -‖d i‖^2/2 := fun i => radial (hx.2 i) (hz.2 i)
  have hj : tangent X d + liftRadial X (fun i => -‖d i‖^2/2) = d := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, tangent, radialPart, liftRadial, he, sub_add_cancel]
  by simp only [corrected, hj]

private theorem growth_numeric {D Q C K J R H E : ℝ} (hd : 0 ≤ D)
    (hr : D ≤ (29/1000)^2) (hm : 0 ≤ K + (C + (Q - J - H)))
    (hk : K = J + R + 10 * 0 - 15/1000 * D)
    (hh : 0 ≤ H) (hR : R ≤ 8*D^2) (he : Q+C + -8*D^2 ≤ E) :
    D/1000000 ≤ E := by
  linarith only [hd, mul_le_mul_of_nonneg_right hr hd, hm, hk, hh, hR, he]

theorem aligned_gap {X d : Config} (hx : admissible X) (hz : admissible (X+d))
    (hs : Stationary X) (hch : Chords X) (hc : Certificate X)
    (hg : Gauge X d) (hr : sizeSq d ≤ (29/1000)^2) :
    sizeSq d/1000000 ≤ energy (X+d) - energy X :=
  have hm := modified_cubic hc d hr
  have hk := congrArg (fun r => quadratic X (tangent X d) + 32 * (∑ i, ⟪X i,d i⟫^2) +
    10 * r - 15/1000 * sizeSq d) (gauge_zero hg)
  growth_numeric (sum_nonneg fun _ _ => sq_nonneg _) hr
    (by rw [← corrected_identity hx hz]; exact hm) hk
    (radial_nonneg hc (fun i => -‖d i‖^2/2)) (radial_small hx hz) (cubic_growth hx hz hr hch hs)

theorem local_gap {s : ℝ} {Y : Config} (hx : admissible (P s)) (hy : admissible Y)
    (hs : Stationary (P s)) (hch : Chords (P s)) (hc : Certificate (P s))
    (hg : (∑ i, ∑ j, (⟪Y i,Y j⟫ - ⟪P s i,P s j⟫)^2) ≤ 2*(749/10000:ℝ)^2) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, sizeSq (Q ∘ Y - P s)/1000000 ≤ energy Y - F s :=
  let ⟨Q,hg',hr⟩ := alignment (frame s) hg
  let d := Q ∘ Y - P s
  have he : P s + d = Q ∘ Y := add_sub_cancel _ _
  have hcon : congruent (P s + d) Y := ⟨Q,Equiv.refl _,fun i => congrFun he i⟩
  have hz := admissible_congruent hcon hy
  ⟨Q, (aligned_gap hx hz hs hch hc hg' hr).trans_eq
    (congrArg (· - energy (P s)) (energy_congruent hcon))⟩

theorem rigidity {s : ℝ} {Y : Config} (hx : admissible (P s)) (hy : admissible Y)
    (hs : Stationary (P s)) (hch : Chords (P s)) (hc : Certificate (P s))
    (he : energy Y ≤ F s)
    (hg : (∑ i, ∑ j, (⟪Y i,Y j⟫ - ⟪P s i,P s j⟫)^2) ≤ 2*(749/10000:ℝ)^2) :
    congruent Y (P s) :=
  let ⟨Q,hQ⟩ := local_gap hx hy hs hch hc hg
  have hd : sizeSq (Q ∘ Y - P s) ≤ 0 := by linarith only [he, hQ]
  have hz := square_zero ((flat_size _).trans_le hd)
  have hzero : Q ∘ Y - P s = 0 := (inflate_flat _).symm.trans
    ((congrArg inflate hz).trans (by ext i j; rfl))
  ⟨Q.symm,Equiv.refl _, fun i =>
    (Q.symm_apply_apply (Y i)).symm.trans (congrArg Q.symm (congrFun (sub_eq_zero.mp hzero) i))⟩

end T22.Local
