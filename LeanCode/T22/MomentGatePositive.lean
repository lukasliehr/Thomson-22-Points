import T22.MomentGateCharge

/-! The conditional square terms in each nonedge payment have
nonnegative multipliers on the actual surviving-path interval. -/
noncomputable section
namespace T22.Labelled.Seal.Gates
open MvPolynomial Finset
open scoped RealInnerProductSpace

variable {q w : ℕ} {Y : Config} {i j : Label}

theorem low_path (u : ℕ) :
    lowerVal u ≤ Price.pathMin u (u*(0.475:ℝ)) := by
  by_cases a : u = 1
  · norm_num [a,lowerVal,lower,Price.pathMin]
  by_cases b : u = 2
  · norm_num [b,lowerVal,lower,Price.pathMin]
  simp only [lowerVal,lower,if_neg a,if_neg b,Price.pathMin,Int.cast_neg,
    Int.cast_one,Nat.cast_one,div_one]
  linarith only [show 0 ≤ 2*(↑u*(0.475:ℝ))^2 / ((u:ℝ) * ((205+795*(u:ℝ))/1000)) by positivity]

theorem limits (s : Moment.Marked.Setup Y q w) (lt : i < j) (e : Rank.Labels.edge q i j = false) :
    let u := Rank.common q i j - mode Y q i j
    lowerVal u ≤ ⟪Y i,Y j⟫ ∧ ⟪Y i,Y j⟫ ≤ upperVal u := by
  have n : j ∉ Price.actual Y q i := fun a => Bool.false_ne_true (e.symm.trans (Price.inserted.mp a).1)
  have h := Price.lost_eq s.s i j
  have u : Rank.common q i j - mode Y q i j = DrawingCounts.common Y i j := by
    rw [mode,if_neg n]; omega
  dsimp only
  constructor
  · rw [mode,if_neg n]
    exact (low_path _).trans ((le_max_left _ _).trans (Price.paths s.s i j))
  · rw [u,upperVal,upper]
    have hi := Moment.Interval.nonedge_bound s.s s.c.gaps lt e
    split
    · rename_i hz
      simpa only [Nat.cast_ofNat,Int.cast_ofNat] using hi 115 (Or.inr (Or.inr ⟨rfl,hz⟩))
    · split
      · rename_i hz
        simpa only [Nat.cast_ofNat,Int.cast_ofNat] using hi 435 (Or.inr (Or.inl ⟨rfl,hz.le⟩))
      · simpa only [Nat.cast_ofNat,Int.cast_ofNat] using hi 475 (Or.inl rfl)

variable (g : Gates)

theorem fee_lower (s : Moment.Marked.Setup Y g.q g.word) (lt : i < j)
    {k : ℕ} (hk : k = mode Y g.q i j)
    {v : Vector3} (hv : v 0 = (Marked.segment g.word i j).coord ⟪Y i,Y j⟫) :
    (g.cost i j k:ℝ)/2^96 ≤ eval v (g.fee i j k) := by
  subst k
  unfold fee
  dsimp only
  split
  · rw [eval_C]
  · rename_i h
    have e := Bool.eq_false_iff.mpr (show Rank.Labels.edge g.q i j ≠ true from
      fun a => h (Or.inr (Or.inl a)))
    have b := limits s lt e
    have ht : eval v ((Marked.segment g.word i j).affine 0) = ⟪Y i,Y j⟫ :=
      Span.eval_affine _ hv
    have ha : |v 0| ≤ 1 := hv.symm ▸ (Marked.segment g.word i j).cube (s.domain i j lt)
    simp only [map_add,map_mul,map_sub,eval_C,ht]
    apply le_add_of_le_of_nonneg
    · refine le_add_of_nonneg_right (mul_nonneg ?_ (squares_nn _ _ v))
      split
      · rw [map_add,map_one,eval_X]
        linarith only [(abs_le.mp ha).1]
      · rw [map_sub,ht,eval_C]
        exact sub_nonneg.mpr b.1
    · exact mul_nonneg (sub_nonneg.mpr b.2) (squares_nn _ _ v)

theorem total (s : Moment.Marked.Setup Y g.q g.word)
    (hs : (0:ℤ) ≤ ∑ i, ∑ j, if i<j then g.cost i j (mode Y g.q i j) else 0)
    {m : Label → Label → ℕ} (hm : ∀ i j, i<j → m i j = mode Y g.q i j)
    {x : Label → Label → Vector3}
    (hx : ∀ i j, i<j → x i j 0 = (Marked.segment g.word i j).coord ⟪Y i,Y j⟫) :
    0 ≤ ∑ i, ∑ j, if i < j then eval (x i j) (g.fee i j (m i j)) else 0 := by
  have h := div_nonneg (Int.cast_nonneg (R:=ℝ) hs) (by positivity : 0 ≤ (2:ℝ)^96)
  simp only [Int.cast_sum,Int.cast_ite,Int.cast_zero,sum_div,ite_div,zero_div] at h
  refine h.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
  split
  · rename_i lt
    rw [hm i j lt]
    exact g.fee_lower s lt rfl (hx i j lt)
  · exact le_rfl

end T22.Labelled.Seal.Gates
