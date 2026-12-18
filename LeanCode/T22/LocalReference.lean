import T22.LocalGap
import T22.FaceBounds

/-! The reference-graph penalty puts an aligned minimizer in the local ball.
The targets need not be symmetric and only the upper triangle is used. -/
noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace
open Finset

theorem chords {s : ℝ} (hcrit : critical s) (hx : admissible (P s)) : Chords (P s) :=
  fun {i j} hij =>
    have ht := Face.inner_lt hcrit.1 i j hij.ne
    have hsq := norm_sub_sq_real (P s i) (P s j)
    by rw [hx.2 i, hx.2 j] at hsq; linarith only [hsq, ht]

theorem reference_rigidity {s : ℝ} {Y : Config} (hcrit : critical s)
    (hx : admissible (P s)) (hy : admissible Y)
    (hs : Stationary (P s)) (hc : Certificate (P s))
    (he : energy Y ≤ F s)
    (hg : (∑ i, ∑ j, (⟪Y i,Y j⟫ - ⟪P s i,P s j⟫)^2) ≤ 2*(749/10000:ℝ)^2) :
    congruent Y (P s) :=
  rigidity hx hy hs (chords hcrit hx) hc he hg

def penalty (Y : Config) (τ : Fin 22 → Fin 22 → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then (⟪Y i,Y j⟫ - τ i j)^2 else 0

def Comparison (X Y : Config) : Prop :=
  ∃ τ : Fin 22 → Fin 22 → ℝ,
    (∀ i j, i < j → |τ i j - ⟪X i,X j⟫| ≤ 2/10^9) ∧
      185.287535345521810745 ≤ energy Y - penalty Y τ / 4000

private theorem perturb {t a b : ℝ} (h : |a-b| ≤ 2/10^9) :
    (t-b)^2 ≤ (1000001/1000000)*(t-a)^2 + 1000001*(2/10^9)^2 :=
  have hs : (a-b)^2 ≤ (2/10^9)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (a-b)) (by norm_num)).mpr h
  by linarith only [hs, sq_nonneg ((t-a)-1000000*(a-b))]

theorem comparison_bound {X Y : Config} (hx : admissible X) (hy : admissible Y)
    (hc : Comparison X Y) (he : energy Y ≤ 185.28753615) :
    (∑ i, ∑ j, (⟪Y i,Y j⟫ - ⟪X i,X j⟫)^2) ≤ 2*(56727/1000000:ℝ)^2 :=
  let ⟨τ, hτ, hp⟩ := hc
  let f := fun i j => (⟪Y i,Y j⟫ - ⟪X i,X j⟫)^2
  let g := fun i j => if i < j then (⟪Y i,Y j⟫ - τ i j)^2 else 0
  let ε : ℝ := 1000001*(2/10^9)^2
  let a : ℝ := 1000001/1000000
  have hd : ∑ i, f i i = 0 := by simp [f, hy.2, hx.2]
  have hs : ∀ i j, f j i = f i j :=
    fun i j => by simp only [f, real_inner_comm (X i) (X j), real_inner_comm (Y i) (Y j)]
  have hb : ∀ i j, (if i < j then f i j + f j i else 0) ≤ 2*(a * g i j + ε) :=
    fun i j => if h : i < j then
      have h₁ : f i j ≤ a * g i j + ε := by
        simpa only [g, if_pos h, f, a, ε] using perturb (t := ⟪Y i,Y j⟫) (hτ i j h)
      by rw [if_pos h, hs i j, ← two_mul]; exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
    else by simp [g,h,ε]; positivity
  have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hb i j
  have hsum : (∑ i, ∑ j, f i j) ≤ 2*(a*penalty Y τ + 484*ε) := by
    rw [sum_diag_cross univ f, hd, zero_add]
    simpa only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, show (22:ℝ)*(22*ε) = 484*ε by ring] using! ht
  show (∑ i, ∑ j, f i j) ≤ _ from by
    dsimp only [a,ε] at hsum
    linarith only [hsum, hp, he]

end T22.Local
