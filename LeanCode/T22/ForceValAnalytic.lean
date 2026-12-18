import T22.ForceValSort

/-! Charged two-point, root-square and signed force contributions. -/
noncomputable section
namespace T22.ForceVal
open T22.Rank.TripleSum T22.ForceLocal Finset
open Rank hiding gram

theorem scaled_bound (p : dirList) {x : ℝ} (hx : |x| ≤ 1) :
    |scaled p x| ≤ norm1 p := by
  exact (abs_sum_le_sum_abs
    (fun k => ForceCross.scaled (p.getD k 0) * CAP.Wsos.tV x k) (range p.length)).trans
    (sum_le_sum fun k _ => (abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (CAP.Wsos.abs_tV_le hx k)))

theorem gram_lower {Y : Config} (ha : admissible Y) (i j : I) : -1 ≤ gram Y i j :=
  Force.gram_neg_one ha i j

theorem mixed_abs {Y : Config} (ha : admissible Y) (i j k : I) :
    |gram Y j k - gram Y i j * gram Y i k| ≤ 1 :=
  ForceCross.dot_bound ha i j k

theorem corrected_pos {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (R : FullRoots) (f : Pairs) :
    0 ≤ rootConst (R.S Y - mixedForce Y f) + pairs (rootPair (R.S Y - mixedForce Y f)) +
      triples (rootMixed (R.S Y - mixedForce Y f)) :=
  have hr := (R.pos ha).trans_eq (root_identity _)
  by
    rw [root_identity]
    simpa only [CAP.ThreePoint.sum3, Pi.sub_apply, sum_sub_distrib] using!
      (sub_nonneg.mpr ((force_zero hs f).trans_le hr))

theorem arg_abs {t : ℝ} (h : t ∈ Set.Icc (-1:ℝ) 0.795) : |arg t| ≤ 1 := by
  rw [arg, abs_le]
  constructor <;> linarith [h.1,h.2]

theorem estimate {r s t u M η : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ M) (he : |u-t| ≤ η) :
    s*(t*r) ≤ r*s*u + η*M := by
  have hmul := mul_le_mul (abs_sub_comm t u |>.trans_le he) hs (abs_nonneg _) ((abs_nonneg _).trans he)
  have h : |(t-u)*s*r| ≤ η*M := by
    simpa only [abs_mul, mul_one] using mul_le_mul hmul hr (abs_nonneg _) ((mul_nonneg
      ((abs_nonneg _).trans he) ((abs_nonneg _).trans hs)))
  linarith only [(abs_le.mp h).2]

theorem rootlen {Y : Config} (ha : admissible Y) (i j : I) :
    Real.sqrt (2 - 2 * gram Y i j) = ‖Y i - Y j‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (Y i - Y j)), norm_sub_sq_real, ha.2, ha.2]
  exact congrArg Real.sqrt (by unfold gram; ring)

namespace Data
variable (D : Data) (Y : Config)

def classes (i : I) := kind D.d i

def roots : FullRoots where
  count := 11
  rank := 12
  amp := fun i m r j =>
    if i = j then 0 else D.amp (D.classes i) (D.classes j) m r (gram Y i j)

def weights (i j : I) := -D.weight (D.classes i) (D.classes j) (gram Y i j)
def corrected := (D.roots Y).S Y - mixedForce Y (D.weights Y)
def zpair (i j : I) := D.zone (D.classes i) (D.classes j) (gram Y i j)

def base (i j : I) := D.basic (D.classes i) (D.classes j) (gram Y i j)
def distributed (i j k : I) :=
  D.share (D.classes i) (D.classes j) (D.classes k) (gram Y i j)

def bonus (i j k : I) :=
  D.adjust (D.classes i) (D.classes j) (D.classes k) (gram Y j k)
def bound (i j k : I) := D.constant (D.classes i) (D.classes j) (D.classes k)

theorem zero : rootConst (D.corrected Y) = 0 := by
  simp [rootConst, corrected, roots, mixedForce, FullRoots.S]

theorem S_eq {i j k : I} (h : i ≠ j) (g : i ≠ k) :
    (D.roots Y).S Y i j k =
    D.angular (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  simp only [FullRoots.S, roots, if_neg h, if_neg g, angular]
  rfl

theorem pair_eq {i j : I} (h : i ≠ j) (ha : admissible Y) :
    rootPair (D.corrected Y) i j =
      (D.rad (edge (D.classes i) (D.classes j))).approx (gram Y i j) -
      (D.rad (edge (D.classes i) (D.classes j))).loss - D.base Y i j +
      (D.weight (D.classes i) (D.classes j) (gram Y i j) +
       D.weight (D.classes j) (D.classes i) (gram Y i j)) *
        (1 + gram Y i j) * ‖Y i - Y j‖⁻¹ / 2 := by
  have e (a b) : (D.roots Y).S Y a a b = 0 := by simp [FullRoots.S, roots]
  have e' (a b) : (D.roots Y).S Y a b a = 0 := by simp [FullRoots.S, roots]
  have f (a b : I) : mixedForce Y (D.weights Y) a a b = 0 := by simp [mixedForce]
  simp only [rootPair, corrected, Pi.sub_apply, e, e', f, self_force,
    coincident ha _ h, coincident ha _ h.symm, D.S_eq Y h h, D.S_eq Y h.symm h.symm,
    weights, base, basic, norm_sub_rev (Y j) (Y i),
    show gram Y j i = gram Y i j from real_inner_comm _ _,
    show ∀ i, gram Y i i = 1 from fun i => by simp [gram,ha.2]]
  ring

theorem radial_le (hv : D.Valid) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.795) {i j : I} (h : i < j) :
    D.base Y i j + rootPair (D.corrected Y) i j ≤ ‖Y i - Y j‖⁻¹ := by
  rw [D.pair_eq Y h.ne ha]
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  have hcl : D.classes j ≠ 2 := kind_ne D.d hj
  have hp := hv.radial (D.classes i) (D.classes j) (fun h => hcl h.2)
    (gram Y i j) ⟨gram_lower ha i j,hc i j h.ne⟩
  rw [rootlen ha] at hp
  linarith only [hp]

theorem term_le (hv : D.Valid) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.795) {i j k : I}
    (h : i ≠ j) (g : i ≠ k) :
    D.corrected Y i j k ≤
      D.term (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  rw [corrected, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, D.S_eq Y h g, mixed_eq _ _ h, term]
  have ht := hv.inv (gram Y i k) ⟨gram_lower ha i k,hc _ _ g⟩
  rw [rootlen ha] at ht
  have hb : |D.weight (D.classes i) (D.classes j) (gram Y i j)| ≤
      norm1 (D.directed (D.classes i) (D.classes j)) :=
    scaled_bound _ (arg_abs ⟨gram_lower ha i j,hc _ _ h⟩)
  simpa only [weights, force, neg_mul, sub_neg_eq_add] using
    add_le_add_right (estimate (mixed_abs ha i j k) hb ht)
      (D.angular (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k))

end Data
end T22.ForceVal

