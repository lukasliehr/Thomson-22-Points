import T22.RefValidate

/-! Complete lookup audit. The only calls to the expensive arithmetic
checker are on the 887 representatives. A separate lookup proof checks
the 1,540 required uses, including both directions of all feature rows. -/

noncomputable section
namespace T22.Labelled.Fold
open Factory Unordered
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536
set_option Elab.async false

private theorem cell0 : ∀ j k : Label, 0 < j → j < k → Valid 0 j k := by decide +kernel
private theorem cell1 : ∀ j k : Label, 1 < j → j < k → Valid 1 j k := by decide +kernel
private theorem cell2 : ∀ j k : Label, 2 < j → j < k → Valid 2 j k := by decide +kernel
private theorem cell3 : ∀ j k : Label, 3 < j → j < k → Valid 3 j k := by decide +kernel
private theorem cell4 : ∀ j k : Label, 4 < j → j < k → Valid 4 j k := by decide +kernel
private theorem cell5 : ∀ j k : Label, 5 < j → j < k → Valid 5 j k := by decide +kernel
private theorem cell6 : ∀ j k : Label, 6 < j → j < k → Valid 6 j k := by decide +kernel
private theorem cell7 : ∀ j k : Label, 7 < j → j < k → Valid 7 j k := by decide +kernel
private theorem cell8 : ∀ j k : Label, 8 < j → j < k → Valid 8 j k := by decide +kernel
private theorem cell9 : ∀ j k : Label, 9 < j → j < k → Valid 9 j k := by decide +kernel
private theorem cell10 : ∀ j k : Label, 10 < j → j < k → Valid 10 j k := by decide +kernel
private theorem cell11 : ∀ j k : Label, 11 < j → j < k → Valid 11 j k := by decide +kernel
private theorem cell12 : ∀ j k : Label, 12 < j → j < k → Valid 12 j k := by decide +kernel
private theorem cell13 : ∀ j k : Label, 13 < j → j < k → Valid 13 j k := by decide +kernel
private theorem cell14 : ∀ j k : Label, 14 < j → j < k → Valid 14 j k := by decide +kernel
private theorem cell15 : ∀ j k : Label, 15 < j → j < k → Valid 15 j k := by decide +kernel
private theorem cell16 : ∀ j k : Label, 16 < j → j < k → Valid 16 j k := by decide +kernel
private theorem cell17 : ∀ j k : Label, 17 < j → j < k → Valid 17 j k := by decide +kernel
private theorem cell18 : ∀ j k : Label, 18 < j → j < k → Valid 18 j k := by decide +kernel
private theorem cell19 : ∀ j k : Label, 19 < j → j < k → Valid 19 j k := by decide +kernel
private theorem cell20 : ∀ j k : Label, 20 < j → j < k → Valid 20 j k := by decide +kernel
private theorem cell21 : ∀ j k : Label, 21 < j → j < k → Valid 21 j k := by decide +kernel

theorem valid : ∀ i j k, i < j → j < k → Valid i j k :=
  fun i j k h e => by
    fin_cases i
    · exact cell0 j k h e
    · exact cell1 j k h e
    · exact cell2 j k h e
    · exact cell3 j k h e
    · exact cell4 j k h e
    · exact cell5 j k h e
    · exact cell6 j k h e
    · exact cell7 j k h e
    · exact cell8 j k h e
    · exact cell9 j k h e
    · exact cell10 j k h e
    · exact cell11 j k h e
    · exact cell12 j k h e
    · exact cell13 j k h e
    · exact cell14 j k h e
    · exact cell15 j k h e
    · exact cell16 j k h e
    · exact cell17 j k h e
    · exact cell18 j k h e
    · exact cell19 j k h e
    · exact cell20 j k h e
    · exact cell21 j k h e

theorem comparison_of_run {s : ℝ} {Y : Config} (hp : Pairs) (r : Run 0 887)
    (hs : s ∈ Set.Icc s₀ (s₀ + 1 / 10^104)) (ha : admissible Y) (hy : Reference.Domain Y) :
    Local.Comparison (T22.P s) Y :=
  have hi := Reference.in_box ha hy
  have pair {i j : Label} (h : i < j) : pairGood Y i j :=
    S.pair_sound E ha hi h.ne (Kronecker.pair_sound h.ne (hp i j h))
  have tr (i j k : Label) (h : i < j) (e : j < k) : Unordered.good Y i j k :=
    checked ha hy ⟨h.ne,(h.trans e).ne,e.ne⟩ (valid i j k h e) r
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

end T22.Labelled.Fold
