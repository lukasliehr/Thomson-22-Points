import T22.RankDominance

/-!
# Dyadic integer rank witnesses
With scale 2^24, numerator h for the lower eigenvalue bound and z for
the upward ratios, all acceptance tests can use arbitrary precision integers.
The proof does not require any assumptions about machine integer overflow.
-/
noncomputable section
namespace T22.Rank

open Matrix Finset

open scoped Matrix

def unit : ℝ := 1 / 2^24
def supportUnit : ℝ := 1 / 2^38

structure Witness where
  B : Raw
  Z : Raw
  shift : ℤ
  h : ℤ
  z : Label → ℤ
  threshold : ℤ
  base : ℤ
  values : Label → Label → ℤ

namespace Witness
variable (w : Witness)

def score : ℤ := 3 * w.threshold + ∑ i, max 0 (w.z i ^ 2 - w.threshold)
def margin : ℤ :=
  (w.base + pairs w.values + 2^14 * trace w.Z + 22 * 2^14 * w.shift - 22 * 2^37) * 2^11 - w.score

structure Valid : Prop where
  symm : w.Z.IsSymm
  hpos : 0 < w.h
  tpos : 0 ≤ w.threshold
  lo : dominant (lower w.B w.h)
  hi : dominant (upper w.B w.Z w.shift w.h w.z)
  strict : 0 < w.margin

def realZ : Table := unit • lift w.Z
def support (i j : Label) : ℝ := supportUnit * w.values i j

private theorem score_eq :
    top (fun i => (unit * w.z i)^2) (unit^2 * w.threshold) = unit^2 * w.score :=
  have hmul (x : ℝ) : max 0 (unit^2 * x) = unit^2 * max 0 x := by
    simpa only [mul_zero] using (mul_max_of_nonneg 0 x (sq_nonneg unit)).symm
  by
    simp only [top, score, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
      Int.cast_max, Int.cast_zero, Int.cast_sub, Int.cast_pow, mul_pow, ← mul_sub, hmul]
    rw [← mul_sum, mul_add (unit^2), mul_left_comm 3 (unit^2)]

private theorem trace_eq :
    trace w.realZ = unit * ((trace w.Z : ℤ) : ℝ) := by
  simp [realZ, lift, Matrix.trace, mul_sum]

private theorem support_eq :
    pairs w.support = supportUnit * ((pairs w.values : ℤ) : ℝ) := by
  simp only [pairs, support, Int.cast_sum, apply_ite (fun k : ℤ => (k : ℝ)), Int.cast_zero,
    mul_sum, mul_ite, mul_zero]

private theorem margin_eq :
    (w.margin : ℝ) / 2^49 = supportUnit * w.base + pairs w.support + trace w.realZ - 22/2 +
      22 * (unit * w.shift) - top (fun i => (unit * w.z i)^2) (unit^2 * w.threshold) / 2 := by
  rw [score_eq, trace_eq, support_eq, margin, unit, supportUnit]
  push_cast
  ring

/-- A valid integer certificate yields strict exclusion when the base
inequality and the pairwise supporting lines have been proved. -/
theorem exclusion {U α : ℝ} (hα : 0 < α) {Y : Config} {p : Label → Label → ℝ}
    (hw : w.Valid) (hy : admissible Y)
    (hist : supportUnit * w.base + pairs p ≤ α * (energy Y - U))
    (hm : supports Y w.realZ p w.support) : U < energy Y :=
  have hg : 0 < (w.h : ℝ) := by exact_mod_cast hw.hpos
  have ht : 0 ≤ unit^2 * w.threshold := mul_nonneg (sq_nonneg _) (by exact_mod_cast hw.tpos)
  have hr := rank_bound hy hist hm ((lift_symm hw.symm).smul unit) hg
    (lower_bound hw.lo) (upper_bound hw.hi hw.symm (r := unit) (by norm_num [unit])) ht
  have hpos : 0 < (w.margin : ℝ) / 2^49 :=
    div_pos (by exact_mod_cast hw.strict) (by norm_num)
  sub_pos.mp (pos_of_mul_pos_right (hpos.trans_le (w.margin_eq.trans_le hr)) hα.le)

end Witness
end T22.Rank
