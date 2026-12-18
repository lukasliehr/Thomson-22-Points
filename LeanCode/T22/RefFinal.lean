import T22.RefFast

/-! The concrete finite goals for C05. Each unordered pair and triple
is checked once, with all orientations supplied by RefComm. -/
noncomputable section
namespace T22.Labelled.Fast
open Factory Unordered MvPolynomial
open scoped RealInnerProductSpace

theorem sound {Y : Config} (ha : admissible Y) (hy : Reference.Domain Y)
    {i j k : Label} (h : CAP.ThreePoint.Distinct3 i j k) (ok : pass i j k = true) :
    Unordered.good Y i j k :=
  have hY : InBox S.I Y := Reference.in_box ha hy
  let x : Vector3 := ![(S.I i j).coord ⟪Y i,Y j⟫, (S.I i k).coord ⟪Y i,Y k⟫, (S.I j k).coord ⟪Y j,Y k⟫]
  have hX : Cube x := fun a => by
    fin_cases a
    · exact (S.I i j).cube (hY i j h.1)
    · exact (S.I i k).cube (hY i k h.2.1)
    · exact (S.I j k).cube (hY j k h.2.2)
  have hu : eval x ((S.I i j).affine 0) = ⟪Y i,Y j⟫ := (S.I i j).eval_affine rfl
  have hv : eval x ((S.I i k).affine 1) = ⟪Y i,Y k⟫ := (S.I i k).eval_affine rfl
  have hw : eval x ((S.I j k).affine 2) = ⟪Y j,Y k⟫ := (S.I j k).eval_affine rfl
  (polynomial h ok x hX (determinant_nonneg ha x i j k hu hv hw)).trans_eq
    (S.data.eval_triplePoly Y x i j k hu hv hw)

def Triples : Prop := ∀ i j k, i < j → j < k → pass i j k = true

theorem comparison {s : ℝ} {Y : Config} (hp : Pairs) (ht : Fast.Triples)
    (hs : s ∈ Set.Icc s₀ (s₀ + 1 / 10^104)) (ha : admissible Y) (hy : Reference.Domain Y) :
    Local.Comparison (T22.P s) Y :=
  have hi := Reference.in_box ha hy
  have pair {i j : Label} (h : i < j) : pairGood Y i j :=
    S.pair_sound E ha hi h.ne (Kronecker.pair_sound h.ne (hp i j h))
  have tr (i j k : Label) (h : i < j) (e : j < k) : Unordered.good Y i j k :=
    sound ha hy ⟨h.ne,(h.trans e).ne,e.ne⟩ (ht i j k h e)
  have total : 185.287535345521810745 ≤ S.bound :=
    (show (185.287535345521810745 : ℝ) =
      (↑(185287535345521810745 : ℕ) : ℝ) / 10^18 by norm_num).trans_le
      (Ledger.total_sound refVerified checked_rounding)
  have he : S.bound = lower (S.data.roots Y) S.c (S.data.zonal Y) S.ε := by
    simp only [Sheet.bound,lower,trace,S.data.eval_rootCost ha,S.data.eval_labelCost ha]
  have hcmp := total.trans (he.trans_le (compare (Y := Y) (share := S.data.shares Y)
    (extra := extras E Y) (S.data.roots_nonneg ha) (S.data.zonal_nonneg ha) (ordered Y tr)
    (fun i j hn => (lt_or_gt_of_ne hn).elim pair (fun e => flip_pair Y j i (pair e)))))
  ⟨Reference.center,Reference.center_bound hs, by
    simpa only [E,penalty_sum Y Reference.center Reference.center_comm,sub_eq_add_neg] using hcmp⟩

end T22.Labelled.Fast
