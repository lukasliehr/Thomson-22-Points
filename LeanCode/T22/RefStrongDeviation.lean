import T22.RefStrongComparison
import T22.MomentTheta

noncomputable section
namespace T22.Labelled.Seal
open Moment.Theta Real Finset
open scoped RealInnerProductSpace

structure Patch where
  p : Bool
  weight : ℕ
  terms : List Moment.Theta.Term

def Patch.sound (a : Patch) : Prop :=
  ∀ x y z : ℝ, x ∈ Set.Icc (0.475:ℝ) 0.795 → y ∈ Set.Icc (0.475:ℝ) 0.795 →
    z ∈ Set.Icc (0.475:ℝ) 0.795 →
    value a.terms (Moment.Theta.north x) (Moment.Theta.north y) (Moment.Theta.north z) ≤ sign a.p * Strong.angle x y z

abbrev Patches := Label → List Patch

def SoundPatches (p : Patches) := ∀ k, ∀ a ∈ p k, a.sound

def coeff (p : Patches) (k : Label) : ℝ :=
  ((p k).map fun a => a.weight / (2:ℝ)^64 * sign a.p).sum

def deviation (q : ℕ) (Y : Config) (p : Patches) (i j k : Label) : ℝ :=
  if Strong.face q i j k then coeff p k * (Strong.corner Y i j k - 2*π / Rank.degree q k) else 0

def bonus (q : ℕ) (Y : Config) (p : Patches) (i j k : Label) : ℝ :=
  deviation q Y p i j k + deviation q Y p j k i + deviation q Y p k i j

theorem face_cyclic (q : ℕ) (i j k : Label) :
    Strong.face q j k i = Strong.face q i j k := by
  simp only [Strong.face,Rank.edge_swap q j i, Rank.edge_swap q k i]
  ac_rfl

theorem swap_deviation (q : ℕ) (Y : Config) (p : Patches) (i j k : Label) :
    deviation q Y p i j k = deviation q Y p j i k :=
  have h : Strong.face q j i k = Strong.face q i j k :=
    by simp only [Strong.face,Rank.edge_swap q j i]; ac_rfl
  have e : Strong.corner Y i j k = Strong.corner Y j i k :=
    by simp only [Strong.corner,Strong.angle,real_inner_comm (Y i) (Y j),
      mul_comm ⟪Y i,Y k⟫ ⟪Y j,Y k⟫,mul_comm (√(1-⟪Y i,Y k⟫^2)) (√(1-⟪Y j,Y k⟫^2))]
  by simp only [deviation,h,e]

theorem incidence {q : ℕ} (hv : Rank.ValidCounts q) (k : Label) :
    (∑ i, ∑ j, if Strong.face q i j k then (1:ℝ) else 0) = 2 * Rank.degree q k :=
  have h (i : Label) : (∑ j, if Strong.face q i j k then (1:ℝ) else 0) =
      2 * (Rank.Labels.edge q k i).toNat :=
    if e : Rank.Labels.edge q k i = true then
      by simp only [face_cyclic q k i,← sum_filter,sum_const,Strong.common_faces hv k i e,
          e,Bool.toNat_true,Nat.cast_one,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
    else by simp [Strong.face,Rank.edge_swap q i k,Bool.eq_false_iff.mpr e]
  by simp only [h,← mul_sum,Rank.degree_eq,Nat.cast_sum]

theorem deviation_sum {q : ℕ} {Y : Config} (hs : Census.State Y q) (ha : Strong.Angles q Y)
    (p : Patches) : Strong.total (deviation q Y p) = 0 :=
  have h (k : Label) : (∑ i, ∑ j, deviation q Y p i j k) = 0 :=
    have he (i j : Label) :
        deviation q Y p i j k = coeff p k * ((if Strong.face q i j k then Strong.corner Y i j k else 0) -
          (2*π / Rank.degree q k)*(if Strong.face q i j k then (1:ℝ) else 0)) :=
      by unfold deviation; split_ifs <;> simp
    have hd : (Rank.degree q k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((Nat.zero_lt_of_lt (hs.deg k).1).ne')
    by simp only [he,← mul_sum,sum_sub_distrib,ha k,incidence hs.toValidCounts]
       field_simp
       ring
  calc
    _ = ∑ k, ∑ i, ∑ j, deviation q Y p i j k := Rank.rotate_sum _
    _ = 0 := sum_eq_zero fun k _ => h k

end T22.Labelled.Seal
