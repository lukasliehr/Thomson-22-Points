import T22.RankSides

/-! The polynomial inequality on one triple suffices, including the
radial corrections on each of the six directed tangent products. -/
noncomputable section
namespace T22.Rank.Sides
open Finset Labels Scalar TripleSum
open scoped RealInnerProductSpace

def kernel (x y : Side) (t : ℝ) : ℝ :=
  (∑ r ∈ range 16, phi x.e.toNat x.t r * phi y.e.toNat y.t r) +
  ∑ m : Fin 12, ∑ r : Fin 16,
    angular (m.val+1) r.val x.e.toNat x.t * angular (m.val+1) r.val y.e.toNat y.t *
      Zonal.Q (m.val+1) x.t y.t t

def zsumAt (t : ℝ) := ∑ k ∈ range 18, (zonal k:ℝ)^2 / 2^98 * Zonal.P (k+1) t

def pair (x : Side) : ℝ :=
  (row x.e).potential x.t - 2*kernel x x 1 - 2*zsumAt x.t

def correction (x y w : Side) : ℝ :=
  (w.t - x.t*y.t)*(row x.e).weight x.t*(row y.e).derivative y.t -
    (row x.e).bound * (row y.e).tolerance

def term (x y w : Side) := kernel x y w.t - correction x y w

def mixed (x y w : Side) :=
  term x y w + term y x w + term x w y + term w x y + term y w x + term w y x

def slack (x y w : Side) :=
  -(C₀:ℝ)/2^49 + (pair x + pair y + pair w)/20 +
    (x.bonus y w + y.bonus x w + w.bonus x y) - mixed x y w

def roots (q : ℕ) (Y : Config) := zeroOrder q Y + (higher q Y).S Y

variable {Y : Config} {q : ℕ} {i j k : Label}

theorem root (q : ℕ) (Y : Config) (i j k : Label) (h : i ≠ j) (h' : i ≠ k) :
    roots q Y i j k = kernel (side q Y i j) (side q Y i k) (TripleSum.gram Y j k) := by
  simp only [roots, Pi.add_apply, zeroOrder, component, if_pos h.symm,
    if_pos h'.symm, Roots.S, higher, if_neg h, if_neg h', kernel, side]
  rfl

theorem weight (q : ℕ) (Y : Config) (i j : Label) :
    multiplier q Y i j = (row (edge q i j)).weight (TripleSum.gram Y i j) :=
  (weight_eq _ _).symm

theorem weights_swap (q : ℕ) (Y : Config) (i j : Label) :
    multiplier q Y i j = multiplier q Y j i := by
  rw [weight, weight, edge_swap q i j, show TripleSum.gram Y i j = TripleSum.gram Y j i from real_inner_comm _ _]

theorem root_pair_eq (ha : admissible Y) (q : ℕ) (hi : i ≠ j) :
    rootPair (roots q Y) i j = 2 * kernel (side q Y i j) (side q Y i j) 1 :=
  have diag (u v) : roots q Y u u v = 0 := by simp [roots, higher, Roots.S, zeroOrder, component]
  have diag' (u v) : roots q Y u v u = 0 := by simp [roots, higher, Roots.S, zeroOrder, component]
  have he (k) : TripleSum.gram Y k k = 1 := by simp [TripleSum.gram, ha.2]
  by simp only [rootPair, diag, diag', root q Y i j j hi hi,
    root q Y j i i hi.symm hi.symm, he, side_swap q Y j i, add_zero, two_mul]

theorem budget_bound (ha : admissible Y) (hm : Mesh Y q) (hi : i ≠ j) :
    pair (side q Y i j) ≤ budget q Y i j :=
  have he : rootPair (adjustedRoot q Y) i j =
      rootPair (roots q Y) i j - rootPair (mixedForce Y (multiplier q Y)) i j := by
    change rootPair (roots q Y - _) _ _ = _
    simp only [rootPair, Pi.sub_apply]
    ring
  have hc := (radial_valid ha hm hi).cost
  have hz : zsumAt (side q Y i j).t = radial Y i j := rfl
  by
    rw [pair, hz, budget, he, root_pair_eq ha q hi, force_diagonal ha (weights_swap q Y) hi, weight]
    simp only [side] at *
    linarith only [hc]

private theorem force_error {u x y x' y' b e : ℝ}
    (hu : |u| ≤ 1) (hx : |x| ≤ b) (hy : |y - y'| ≤ e)
    (he : x' = x * (y' * u)) : u*x*y - b*e ≤ x' :=
  have h1 : |u*x| ≤ b := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hu (abs_nonneg x)).trans
      ((one_mul _).trans_le hx)
  have h2 : |u*x*(y-y')| ≤ b*e := by
    rw [abs_mul]
    exact mul_le_mul h1 hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  by linarith only [he, (abs_le.mp h2).2]

theorem corner (ha : admissible Y) (hm : Mesh Y q) (hij : i ≠ j) (hik : i ≠ k) :
    adjustedRoot q Y i j k ≤ term (side q Y i j) (side q Y i k) (side q Y j k) :=
  have ht : correction (side q Y i j) (side q Y i k) (side q Y j k) ≤
      mixedForce Y (multiplier q Y) i j k :=
    force_error (mixed_abs ha i j k) (radial_valid ha hm hij).amplitude
      (radial_valid ha hm hik).error
      ((mixed_eq Y _ hij).trans (by simp only [weight, side]))
  sub_le_sub (root q Y i j k hij hik).le ht

theorem mixed_bound (ha : admissible Y) (hm : Mesh Y q)
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    rootMixed (adjustedRoot q Y) i j k ≤ mixed (side q Y i j) (side q Y i k) (side q Y j k) :=
  have h1 := corner ha hm a b
  have h2 := corner ha hm b a
  have h3 := corner ha hm a.symm c
  have h4 := corner ha hm c a.symm
  have h5 := corner ha hm b.symm c.symm
  have h6 := corner ha hm c.symm b.symm
  by
    simp only [side_swap q Y j i, side_swap q Y k i, side_swap q Y k j] at h2 h3 h4 h5 h6
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5) h6

theorem complete (ha : admissible Y) (hm : Mesh Y q)
    (hP : ∀ i j k, i < j → j < k →
      0 ≤ slack (side q Y i j) (side q Y i k) (side q Y j k)) :
    Four q Y := by
  intro i j k hij hjk
  have hik := hij.trans hjk
  have ht := hP i j k hij hjk
  have hb := mixed_bound ha hm hij.ne hik.ne hjk.ne
  have alloc (a b c : Label) : allocation q Y a b c =
      budget q Y a b / 20 + (side q Y a b).bonus (side q Y a c) (side q Y b c) := rfl
  simp only [shares, alloc, side_swap q Y j i, side_swap q Y k i, side_swap q Y k j]
  unfold slack at ht
  linarith only [ht,hb,budget_bound ha hm hij.ne,budget_bound ha hm hik.ne,budget_bound ha hm hjk.ne]

end T22.Rank.Sides
