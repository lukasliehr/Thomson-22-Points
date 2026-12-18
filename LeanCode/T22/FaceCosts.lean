import T22.FaceTrig

noncomputable section
open Real
open T22.Drawing.Angle (rad)
namespace T22.Drawing.Filter

variable {u v θ : ℝ}
def Gap (a b u v θ : ℝ) : Prop := 0 ≤ θ ∧ cos θ * (rad u*rad v) ≤ b-u*v ∧
    u ∈ Set.Icc a 0.795 ∧ v ∈ Set.Icc a 0.795

theorem Gap.swap {a b : ℝ} (h : Gap a b u v θ) : Gap a b v u θ :=
  ⟨h.1,by rw [mul_comm (rad v),mul_comm v u]; exact h.2.1,h.2.2.2,h.2.2.1⟩

theorem t₀ (h : Gap 0.475 0.795 u v θ)
    (hl : 0.475 ≤ u) (hr : u ≤ 0.795) (hz : 0.475 ≤ v) : 0.672 ≤ θ :=
  have ub := h.2.2.1
  have vb := h.2.2.2
  have e : fits 0.795 0.7822 u v :=
    rectangle (l := 0.475) (h := 0.795) (m := 0.475) (n := 0.795)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hl,hr⟩ ⟨hz,vb.2⟩
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
  bound ⟨le_trans (by norm_num) ub.1,ub.2⟩ ⟨le_trans (by norm_num) vb.1,vb.2⟩
    e h.2.1 h.1 (by linarith only [pi_gt_three])
    (quarter (by norm_num) (by norm_num) (by norm_num))

theorem t₁ (h : Gap 0.475 0.795 u v θ)
    (hl : 0.515 ≤ u) (hr : u ≤ 0.719) (hz : 0.475 ≤ v) : 0.7347 ≤ θ :=
  have ub := h.2.2.1
  have vb := h.2.2.2
  have e : fits 0.795 0.7418 u v :=
    rectangle (l := 0.515) (h := 0.719) (m := 0.475) (n := 0.795)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hl,hr⟩ ⟨hz,vb.2⟩
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
  bound ⟨le_trans (by norm_num) ub.1,ub.2⟩ ⟨le_trans (by norm_num) vb.1,vb.2⟩
    e h.2.1 h.1 (by linarith only [pi_gt_three])
    (quarter (by norm_num) (by norm_num) (by norm_num))

theorem t₂ (h : Gap 0.475 0.795 u v θ)
    (hl : 0.719 ≤ u) (hr : u ≤ 0.760) (hz : 0.475 ≤ v) : 0.7077 ≤ θ :=
  have ub := h.2.2.1
  have vb := h.2.2.2
  have e : fits 0.795 0.7594 u v :=
    rectangle (l := 0.719) (h := 0.760) (m := 0.475) (n := 0.795)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hl,hr⟩ ⟨hz,vb.2⟩
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
  bound ⟨le_trans (by norm_num) ub.1,ub.2⟩ ⟨le_trans (by norm_num) vb.1,vb.2⟩
    e h.2.1 h.1 (by linarith only [pi_gt_three])
    (quarter (by norm_num) (by norm_num) (by norm_num))

theorem t₃ (h : Gap 0.475 0.795 u v θ)
    (hl : 0.760 ≤ u) (hr : u ≤ 0.785) (hz : 0.475 ≤ v) : 0.6827 ≤ θ :=
  have ub := h.2.2.1
  have vb := h.2.2.2
  have e : fits 0.795 0.775 u v :=
    rectangle (l := 0.760) (h := 0.785) (m := 0.475) (n := 0.795)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hl,hr⟩ ⟨hz,vb.2⟩
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
  bound ⟨le_trans (by norm_num) ub.1,ub.2⟩ ⟨le_trans (by norm_num) vb.1,vb.2⟩
    e h.2.1 h.1 (by linarith only [pi_gt_three])
    (quarter (by norm_num) (by norm_num) (by norm_num))

theorem q₁ (h : Gap 0.515 0.475 u v θ)
    (hl : 0.719 ≤ u) (hr : u ≤ 0.795) (hz : 0.515 ≤ v) : 1.3876 ≤ θ :=
  have ub := h.2.2.1
  have vb := h.2.2.2
  have e : fits 0.475 0.18 u v :=
    rectangle (l := 0.719) (h := 0.795) (m := 0.515) (n := 0.795)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hl,hr⟩ ⟨hz,vb.2⟩
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
  bound ⟨le_trans (by norm_num) ub.1,ub.2⟩ ⟨le_trans (by norm_num) vb.1,vb.2⟩
    e h.2.1 h.1 (by linarith only [pi_gt_three])
    (half (by norm_num) (by norm_num))

theorem q₂ (h : Gap 0.515 0.475 u v θ)
    (hl : 0.760 ≤ u) (hr : u ≤ 0.795) (hz : 0.515 ≤ v) : 1.4126 ≤ θ :=
  have ub := h.2.2.1
  have vb := h.2.2.2
  have e : fits 0.475 0.155 u v :=
    rectangle (l := 0.760) (h := 0.795) (m := 0.515) (n := 0.795)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hl,hr⟩ ⟨hz,vb.2⟩
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
  bound ⟨le_trans (by norm_num) ub.1,ub.2⟩ ⟨le_trans (by norm_num) vb.1,vb.2⟩
    e h.2.1 h.1 (by linarith only [pi_gt_three])
    (half (by norm_num) (by norm_num))

theorem q₃ (h : Gap 0.515 0.475 u v θ)
    (hl : 0.785 ≤ u) (hr : u ≤ 0.795) (hz : 0.515 ≤ v) : 1.4236 ≤ θ :=
  have ub := h.2.2.1
  have vb := h.2.2.2
  have e : fits 0.475 0.14 u v :=
    rectangle (l := 0.785) (h := 0.795) (m := 0.515) (n := 0.795)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hl,hr⟩ ⟨hz,vb.2⟩
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
  bound ⟨le_trans (by norm_num) ub.1,ub.2⟩ ⟨le_trans (by norm_num) vb.1,vb.2⟩
    e h.2.1 h.1 (by linarith only [pi_gt_three])
    (half (by norm_num) (by norm_num))

theorem q₄ (h : Gap 0.515 0.475 u v θ)
    (hl : 0.719 ≤ u) (hr : u ≤ 0.795) (hz : 0.719 ≤ v) : 1.4866 ≤ θ :=
  have ub := h.2.2.1
  have vb := h.2.2.2
  have e : fits 0.475 0.08 u v :=
    rectangle (l := 0.719) (h := 0.795) (m := 0.719) (n := 0.795)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hl,hr⟩ ⟨hz,vb.2⟩
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
  bound ⟨le_trans (by norm_num) ub.1,ub.2⟩ ⟨le_trans (by norm_num) vb.1,vb.2⟩
    e h.2.1 h.1 (by linarith only [pi_gt_three])
    (half (by norm_num) (by norm_num))

theorem q₅ (h : Gap 0.515 0.475 u v θ)
    (hl : 0.626 ≤ u) (hr : u ≤ 0.795) (hz : 0.626 ≤ v) : 1.4246 ≤ θ :=
  have ub := h.2.2.1
  have vb := h.2.2.2
  have e : fits 0.475 0.14 u v :=
    rectangle (l := 0.626) (h := 0.795) (m := 0.626) (n := 0.795)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨hl,hr⟩ ⟨hz,vb.2⟩
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
      (endpoint _ _ _ _ (by norm_num) (by norm_num)) (endpoint _ _ _ _ (by norm_num) (by norm_num))
  bound ⟨le_trans (by norm_num) ub.1,ub.2⟩ ⟨le_trans (by norm_num) vb.1,vb.2⟩
    e h.2.1 h.1 (by linarith only [pi_gt_three])
    (half (by norm_num) (by norm_num))

theorem t_fee (h : Gap 0.475 0.795 u v θ) (hl : 0.515 ≤ u) : 0.7347 - fee u ≤ θ :=
  if h₁ : u < 0.719 then by rw [fee,if_pos h₁,sub_zero];exact t₁ h hl h₁.le h.2.2.2.1
  else if h₂ : u < 0.760 then
    by rw [fee,if_neg h₁,if_pos h₂]; linarith only [t₂ h (le_of_not_gt h₁) h₂.le h.2.2.2.1]
  else if h₃ : u < 0.785 then
    by rw [fee,if_neg h₁,if_neg h₂,if_pos h₃]; linarith only [t₃ h (le_of_not_gt h₂) h₃.le h.2.2.2.1]
  else by
    rw [fee,if_neg h₁,if_neg h₂,if_neg h₃]
    linarith only [t₀ h h.2.2.1.1 h.2.2.1.2 h.2.2.2.1]

theorem q_fee_one (h : Gap 0.515 0.475 u v θ) (base : 1.3606 ≤ θ) : 1.3606 + fee u ≤ θ :=
  if h₁ : u < 0.719 then by rw [fee,if_pos h₁,add_zero];exact base
  else if h₂ : u < 0.760 then
    by rw [fee,if_neg h₁,if_pos h₂]; linarith only [q₁ h (le_of_not_gt h₁) h.2.2.1.2 h.2.2.2.1]
  else if h₃ : u < 0.785 then
    by rw [fee,if_neg h₁,if_neg h₂,if_pos h₃]; linarith only [q₂ h (le_of_not_gt h₂) h.2.2.1.2 h.2.2.2.1]
  else by
    rw [fee,if_neg h₁,if_neg h₂,if_neg h₃]
    linarith only [q₃ h (le_of_not_gt h₃) h.2.2.1.2 h.2.2.2.1]

theorem q_fee (h : Gap 0.515 0.475 u v θ) (base : 1.3606 ≤ θ) :
    1.3606 + fee u + fee v ≤ θ :=
  if h₁ : u < 0.719 then by
    have hh : fee u = 0 := if_pos h₁
    rw [hh,add_zero];exact q_fee_one h.swap base
  else if h₂ : v < 0.719 then by
    have hh : fee v = 0 := if_pos h₂
    rw [hh,add_zero];exact q_fee_one h base
  else by linarith only [q₄ h (le_of_not_gt h₁) h.2.2.1.2 (le_of_not_gt h₂),(fee_bounds u).2,(fee_bounds v).2]

end T22.Drawing.Filter
