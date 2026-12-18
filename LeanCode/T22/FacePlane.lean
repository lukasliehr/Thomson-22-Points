import T22.FaceDet

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace T22.Face

set_option maxHeartbeats 1000000

/-- Cramer's rule excludes a positive supporting functional from taking its
full value both at x and at y, whenever x + 2y lies strictly inside the
simplex whose remaining vertices are 0, a, b, c. -/
theorem exclude_pair (v x y a b c : V) (h : ℝ) (hh : 0 < h)
    (ha : ⟪v,a⟫ ≤ h) (hb : ⟪v,b⟫ ≤ h) (hc : ⟪v,c⟫ ≤ h)
    (hx : ⟪v,x⟫ = h) (hy : ⟪v,y⟫ = h)
    (hp : 0 < det x b c + 2 * det y b c)
    (hq : 0 < det x c a + 2 * det y c a)
    (hr : 0 < det x a b + 2 * det y a b)
    (hs : det x b c + 2 * det y b c + (det x c a + 2 * det y c a) +
      (det x a b + 2 * det y a b) < 3 * det a b c) : False :=
  have hx' := cramer v x a b c
  have hy' := cramer v y a b c
  have hu := mul_le_mul_of_nonneg_left ha hp.le
  have hv := mul_le_mul_of_nonneg_left hb hq.le
  have hw := mul_le_mul_of_nonneg_left hc hr.le
  have ht := mul_lt_mul_of_pos_right hs hh
  by
    rw [hx] at hx'
    linarith only [hx', (congrArg (det a b c * ·) hy).symm.trans hy', hu, hv, hw, ht]

theorem det_pos {x : Config} (hc : ∀ i, Cell (x i) (table i))
    (i j k : Label) (h : 1800000000 < detI i j k) :
    0 < det (x i) (x j) (x k) :=
  have ht : (1800000000 : ℝ) < (detI i j k : ℝ) := by exact_mod_cast h
  by linarith only [ht, (abs_le.mp (det_bound hc i j k)).1]

theorem facet_gap {x : Config} (hc : ∀ i, Cell (x i) (table i))
    (a b c i : Label)
    (h : detI i b c + detI i c a + detI i a b + 7200000000 < detI a b c) :
    det (x i) (x b) (x c) + det (x i) (x c) (x a) + det (x i) (x a) (x b) <
      det (x a) (x b) (x c) :=
  have ht : (detI i b c : ℝ) + detI i c a + detI i a b + 7200000000 < detI a b c :=
    by exact_mod_cast h
  by linarith only [ht, (abs_le.mp (det_bound hc a b c)).1, (abs_le.mp (det_bound hc i b c)).2,
    (abs_le.mp (det_bound hc i c a)).2, (abs_le.mp (det_bound hc i a b)).2]

theorem weighted_det_pos {x : Config} (hc : ∀ i, Cell (x i) (table i))
    (i j b c : Label) (h : 5400000000 < detI i b c + 2 * detI j b c) :
    0 < det (x i) (x b) (x c) + 2 * det (x j) (x b) (x c) :=
  have ht : (5400000000 : ℝ) < (detI i b c : ℝ) + 2 * detI j b c := by exact_mod_cast h
  by linarith only [ht, (abs_le.mp (det_bound hc i b c)).1, (abs_le.mp (det_bound hc j b c)).1]

theorem weighted_gap {x : Config} (hc : ∀ i, Cell (x i) (table i))
    (i j a b c : Label)
    (h : detI i b c + 2 * detI j b c + (detI i c a + 2 * detI j c a) +
      (detI i a b + 2 * detI j a b) + 21600000000 < 3 * detI a b c) :
    det (x i) (x b) (x c) + 2 * det (x j) (x b) (x c) +
      (det (x i) (x c) (x a) + 2 * det (x j) (x c) (x a)) +
      (det (x i) (x a) (x b) + 2 * det (x j) (x a) (x b)) < 3 * det (x a) (x b) (x c) :=
  have ht : (detI i b c : ℝ) + 2 * detI j b c + (detI i c a + 2 * detI j c a) +
      (detI i a b + 2 * detI j a b) + 21600000000 < 3 * detI a b c := by exact_mod_cast h
  by linarith only [ht, (abs_le.mp (det_bound hc a b c)).1,
    (abs_le.mp (det_bound hc i b c)).2, (abs_le.mp (det_bound hc i c a)).2,
    (abs_le.mp (det_bound hc i a b)).2, (abs_le.mp (det_bound hc j b c)).2,
    (abs_le.mp (det_bound hc j c a)).2, (abs_le.mp (det_bound hc j a b)).2]

end T22.Face

