import T22.RankSpectral
import T22.RankRadialData
import T22.RankRadialProof

/-! Rigorous radial substitutions on both edge intervals. -/
noncomputable section
namespace T22.Rank.Sides
open Finset Labels Scalar TripleSum CAP.Wsos
open scoped RealInnerProductSpace

structure Side where
  e : Bool
  t : ℝ

def side (q : ℕ) (Y : Config) (i j : Label) : Side := ⟨edge q i j, TripleSum.gram Y i j⟩

def row : Bool → Radial.Row
  | false => Radial.a220
  | true => Radial.a221

theorem certified : ∀ b, Radial.certified b (row b)
  | false => Radial.good220
  | true => Radial.good221

def Side.allowed (x : Side) : Prop :=
  if x.e then 0.334978 ≤ x.t ∧ x.t ≤ 0.795 else -1 ≤ x.t ∧ x.t ≤ 0.475

def Side.bonus (x y w : Side) :=
  fixed.shareValue x.e.toNat (y.e.toNat+w.e.toNat) (Kind.arg x.e.toNat x.t)

theorem side_swap (q : ℕ) (Y : Config) (i j : Label) : side q Y i j = side q Y j i :=
  congrArg₂ Side.mk (edge_swap _ _ _) (real_inner_comm _ _)

private theorem st00 : tangentMultiplier 0 0 = 23176265477588 := by decide +kernel
private theorem st01 : tangentMultiplier 0 1 = -235949148339 := by decide +kernel
private theorem st02 : tangentMultiplier 0 2 = 1800661608087 := by decide +kernel
private theorem st03 : tangentMultiplier 0 3 = 1852445143 := by decide +kernel
private theorem st10 : tangentMultiplier 1 0 = 29469442447399 := by decide +kernel
private theorem st11 : tangentMultiplier 1 1 = 3696776233910 := by decide +kernel
private theorem st12 : tangentMultiplier 1 2 = 574241681078 := by decide +kernel
private theorem st13 : tangentMultiplier 1 3 = 258756506644 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem weight_eq (e : Bool) (t : ℝ) : (row e).weight t =
    (∑ k ∈ range 4, (tangentMultiplier e.toNat k : ℝ) * tV (Kind.arg e.toNat t) k)/2^49 := by
  cases e <;>
    norm_num [row, Radial.Row.weight, Radial.a220, Radial.a221, Radial.eval, Kind.arg,
       Kind.shift, Kind.width, sum_range_succ, tV, st00, st01, st02, st03, st10, st11, st12, st13] <;>
    ring

variable {Y : Config} {q : ℕ} {i j : Label}

theorem allowed (ha : admissible Y) (hm : Mesh Y q) (h : i ≠ j) : (side q Y i j).allowed :=
  if he : edge q i j = true then by
    simpa only [Side.allowed, side, he, if_true, TripleSum.gram] using!
      And.intro (hm.edgeLo _ _ he) (hm.cap i j h)
  else
    have hn := Bool.eq_false_iff.mpr he
    have hu : ⟪Y i,Y j⟫ ≤ 0.475 :=
      (lt_or_gt_of_ne h).elim (fun e => hm.nonedge _ _ e hn)
        (fun e => by rw [real_inner_comm]; exact hm.nonedge _ _ e ((edge_swap q j i).trans hn))
    by simpa [Side.allowed, side, hn, TripleSum.gram] using! And.intro (gram_lower ha i j) hu

theorem radial_valid (ha : admissible Y) (hm : Mesh Y q) (h : i ≠ j) :
    Radial.Valid (row (edge q i j)) ‖Y i - Y j‖ (TripleSum.gram Y i j) :=
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne h))
  have he : ‖Y i - Y j‖^2 = 2 - 2 * TripleSum.gram Y i j :=
    by simp [norm_sub_sq_real,ha.2,TripleSum.gram]; ring
  have hb := allowed ha hm h
  have hc : Radial.goodChord (edge q i j) ‖Y i - Y j‖ :=
    ⟨hn, by
      cases ht : edge q i j <;>
        simp only [Side.allowed, side, ht, Bool.false_eq_true, if_false, if_true] at hb <;>
        norm_num [Radial.minSq, Radial.maxSq] <;> constructor <;> linarith only [he, hb.1, hb.2]⟩
  Radial.sound (certified _) hc he

theorem mixed_abs (ha : admissible Y) (i j k : Label) :
    |TripleSum.gram Y j k - TripleSum.gram Y i j * TripleSum.gram Y i k| ≤ 1 :=
  let v := Y j - TripleSum.gram Y i j • Y i
  have he : ⟪v,Y k⟫ = TripleSum.gram Y j k - TripleSum.gram Y i j * TripleSum.gram Y i k := by
    simp only [v, TripleSum.gram, inner_sub_left, real_inner_smul_left]
  have hv : ‖v‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simp only [v, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (Y i) (Y j), norm_smul,
      Real.norm_eq_abs, ha.2, mul_one, sq_abs, TripleSum.gram]
    nlinarith only [sq_nonneg ⟪Y i,Y j⟫]
  he ▸ ((abs_real_inner_le_norm v (Y k)).trans (by simpa [ha.2] using hv))

end T22.Rank.Sides
