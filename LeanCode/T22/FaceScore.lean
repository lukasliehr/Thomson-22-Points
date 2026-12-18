import T22.FaceMask

noncomputable section
namespace T22.Drawing.Filter
variable {w : I → Bool} {u θ : I → ℝ} {i : I}

theorem legal.back (h : legal w) (hi : w i = true) : w (i-1) = false :=
  Bool.eq_false_iff.mpr fun e =>
    Bool.false_ne_true (by simpa only [sub_add_cancel,hi] using (h.1 _ e).symm)

theorem plus (i : I) : i+1+1 = i+2 := by rw [add_assoc];rfl

theorem inserted_cost (hw : legal w) (hi : w i = true)
    (gap : Gap 0.515 0.475 (u (i-1)) (u (i+1)) (θ (i-1)+θ i))
    (lb : 1.3606 ≤ θ (i-1)+θ i)
    (l : w (i-2) = true → 0.626 ≤ u (i-1))
    (r : w (i+2) = true → 0.626 ≤ u (i+1)) :
    price w u i ≤ block w θ i :=
  have h := q_fee gap lb
  by
    simp only [price,cost,block,leftFee,rightFee,hw.back hi,hi,Bool.not_true,
      add_sub_cancel_right,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false,ite_true]
    cases hm : w (i-2) <;> cases hp : w (i+2) <;> norm_num
    · linarith only [h]
    · linarith only [h,(fee_bounds (u (i+1))).1]
    · linarith only [h,(fee_bounds (u (i-1))).1]
    · linarith only [q₅ gap (l hm) gap.2.2.1.2 (r hp)]

theorem skipped_cost (hw : legal w) (hi : w (i+1) = true) :
    price w u i ≤ block w θ i :=
  have hn : w i = false := by simpa only [add_sub_cancel_right] using hw.back hi
  have hp : w (i+2) = false := by simpa only [plus i] using hw.1 _ hi
  by norm_num [price,cost,block,leftFee,rightFee,show i-1+2 = i+1 by abel,hn,hp,hi]

theorem strong_cost (hi : w i = false) (hn : w (i+1) = false)
    (gap : Gap 0.475 0.795 (u i) (u (i+1)) (θ i))
    (l : w (i-1) = true → 0.515 ≤ u i) (r : w (i+2) = true → 0.515 ≤ u (i+1)) :
    price w u i ≤ block w θ i :=
  have h := t₀ gap gap.2.2.1.1 gap.2.2.1.2 gap.2.2.2.1
  have hr := (fee_bounds (u (i+1))).1
  by
    norm_num [price,block,leftFee,rightFee,cost,hi,hn,show i-1+2 = i+1 by abel,
      show i+2-1 = i+1 by abel]
    cases hm : w (i-1) <;> cases hp : w (i+2) <;> norm_num
    · linarith only [h]
    · linarith only [t_fee gap.swap (r hp)]
    · linarith only [t_fee gap (l hm)]
    · linarith only [t_fee gap (l hm),hr]

end T22.Drawing.Filter
