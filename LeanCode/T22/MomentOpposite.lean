import T22.MomentRim

/-! A two-inequality proof of the opposite-edge cap. The lower bound
on the product jk is the upper-corner rectangle inequality, and the
resulting quadratic only needs to be tested at j+k = 1+x. -/
noncomputable section
namespace T22.Moment.Rim
open Real Price.Chart FaceDraw Census Strong Rank.Labels
open scoped RealInnerProductSpace

theorem polygon {x j k : ℝ} (hx : x ∈ Set.Icc (0.334978:ℝ) 0.475)
    (hj : j ∈ Set.Icc (0.515:ℝ) 0.795) (hk : k ∈ Set.Icc (0.515:ℝ) 0.795)
    (hs : j+k ≤ 1+x) :
    2*(j^2+k^2-2*x*j*k) ≤ (1-x^2)*(41/32 + 15/32*x) :=
  have hp : 0 ≤ 1+x := by linarith only [hx.1]
  have h₁ : 0 ≤ j+k - 0.59*(1+x) := by linarith only [hx.2,hj.1,hk.1]
  have h₂ : 2*(1+x) - 4*0.795*(1+x-0.795) ≤ (1-x)*(41/32+15/32*x) :=
    by linarith only [hx.1,hx.2,mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  by linarith only [mul_le_mul_of_nonneg_left h₂ hp,
    mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hj.2) (sub_nonneg.mpr hk.2)),
    mul_nonneg (sub_nonneg.mpr hs) h₁]

variable {a b c d n : V} {x : ℝ}

def chord (c d : V) (r : ℝ) := r • c + (1-r) • d

theorem chord_bound (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (r : ℝ) :
    1 + ⟪c,d⟫ ≤ 2 * ⟪chord c d r,chord c d r⟫ :=
  have h : 0 ≤ 1-⟪c,d⟫ :=
    by linarith only [norm_sub_sq_real c d,congrArg (·^2) hc,congrArg (·^2) hd,
      sq_nonneg ‖c-d‖]
  by
    simp only [chord,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm d c]
    simp only [real_inner_self_eq_norm_sq,hc,hd]
    rw [real_inner_comm d c] at h
    linarith only [mul_nonneg (sq_nonneg (2*r-1)) h]

theorem from_chord (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hx : ⟪a,b⟫ ∈ Set.Icc (0.334978:ℝ) 0.475)
    (r : ℝ) (hv : vol a b (chord c d r) = 0)
    (hj : ⟪a,chord c d r⟫ ∈ Set.Icc (0.515:ℝ) 0.795)
    (hk : ⟪b,chord c d r⟫ ∈ Set.Icc (0.515:ℝ) 0.795)
    (hs : ⟪a,chord c d r⟫ + ⟪b,chord c d r⟫ ≤ 1+⟪a,b⟫) :
    ⟪c,d⟫ ≤ 9/32 + 15/32*⟪a,b⟫ :=
  have hp : 0 < 1-⟪a,b⟫^2 := by nlinarith only [hx.1,hx.2]
  have he := polar (c := chord c d r) (d := chord c d r) ha hb
  le_of_mul_le_mul_left (by
    rw [hv] at he
    linarith only [polygon hx hj hk hs,he,mul_le_mul_of_nonneg_left (chord_bound hc hd r) hp.le]) hp

theorem chord_mem {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1)
    (h : ⟪a,c⟫ ∈ Set.Icc (0.515:ℝ) 0.795)
    (k : ⟪a,d⟫ ∈ Set.Icc (0.515:ℝ) 0.795) :
    ⟪a,chord c d r⟫ ∈ Set.Icc (0.515:ℝ) 0.795 :=
  have eq := sub_nonneg.mpr ht
  by rw [chord,inner_add_right,real_inner_smul_right,real_inner_smul_right]
     exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 hr,mul_le_mul_of_nonneg_left k.1 eq],
       by linarith only [mul_le_mul_of_nonneg_left h.2 hr,mul_le_mul_of_nonneg_left k.2 eq]⟩

def point (a b c d : V) := |vol a b d| / (|vol a b c| + |vol a b d|)

theorem point_data (h : vol a b c * vol a b d < 0) :
    0 ≤ point a b c d ∧ point a b c d ≤ 1 ∧ vol a b (chord c d (point a b c d)) = 0 :=
  have h₁ := abs_pos.mpr (left_ne_zero_of_mul h.ne)
  have h₂ := abs_pos.mpr (right_ne_zero_of_mul h.ne)
  have hp := add_pos h₁ h₂
  have eq : |vol a b d| * vol a b c + |vol a b c| * vol a b d = 0 :=
    (mul_neg_iff.mp h).elim
      (fun t => by rw [abs_of_neg t.2,abs_of_pos t.1]; ring)
      (fun t => by rw [abs_of_pos t.2,abs_of_neg t.1]; ring)
  have lin (r : ℝ) : vol a b (chord c d r) = r * vol a b c + (1-r)*vol a b d := by
    simp [chord,vol]; ring
  ⟨(div_pos h₂ hp).le,(div_le_one hp).mpr (le_add_of_nonneg_left h₁.le),
    by rw [lin,point];field_simp;linarith only [eq]⟩

theorem chord_average (h : vol a b c * vol a b d < 0)
    (slope : 0 ≤ gap ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ / |vol a b c| +
      gap ⟪a,b⟫ ⟪a,d⟫ ⟪b,d⟫ / |vol a b d|) :
    ⟪a,chord c d (point a b c d)⟫ + ⟪b,chord c d (point a b c d)⟫ ≤ 1+⟪a,b⟫ :=
  have h₁ := abs_pos.mpr (left_ne_zero_of_mul h.ne)
  have h₂ := abs_pos.mpr (right_ne_zero_of_mul h.ne)
  have hp := add_pos h₁ h₂
  have eq := mul_nonneg (mul_pos h₁ h₂).le slope
  by
    field_simp at eq
    simp only [chord,point,inner_add_right,real_inner_smul_right]
    field_simp
    unfold gap at eq
    linarith only [eq]

theorem opposite {Y : Config} {q : ℕ} {i j k l : Vertex}
    (s : State Y q) (hg : Drawing.Gaps Y) (f : Price.Fan Y q)
    (h : face q i j k = true) (h' : face q i j l = true) (ne : k ≠ l)
    (weak : ⟪Y i,Y j⟫ < 0.475) :
    ⟪Y k,Y l⟫ ≤ 9/32 + 15/32*⟪Y i,Y j⟫ :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using h
  let ⟨⟨_,il⟩,jl⟩ := show (edge q i j = true ∧ edge q i l = true) ∧ edge q j l = true
    from by simpa only [face,Bool.and_eq_true] using h'
  let ⟨v,w,_,hw,hi,hj,hk,le⟩ := s.height _ _ _ ij ik jk
  have hu := s.minimal.1.2
  have e := f.opposite h h' ne
  have ac := side s hg h weak
  have ad := side s hg h' weak
  have ch := Price.Chart.slope (hu i) (hu j) ac.lpos e
    (lt_trans (by norm_num) hw) hi hj hk (le weak _ il jl)
  have ⟨p,u,r⟩ := point_data e
  from_chord (hu i) (hu j) (hu k) (hu l) ac.ab _ r
    (chord_mem p u ac.ac ad.ac) (chord_mem p u ac.bc ad.bc) (chord_average e ch)

end T22.Moment.Rim
