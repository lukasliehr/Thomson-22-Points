import T22.MomentSlope

/-! Three signed two-face bounds. The rim-sum estimate follows by
averaging a linear and a quartic error bound. This avoids a case
analysis on two normalized radii. -/
noncomputable section
namespace T22.Moment.Rim
open Data Real Price.Chart FaceDraw Census Strong Rank.Labels
open scoped RealInnerProductSpace

variable {x a b c d : ℝ}

theorem linear (s : Data x a b) (h : 0 ≤ gap x a b) :
    -(0.184 * gap x a b) ≤ Data.diff x a b :=
  have e : offset x a b ≤ 0.184 * denom x a b :=
    by linarith only [s.den_lower h,s.offset_range.2]
  have hn : 0 ≤ reduced x a b := (by norm_num : (0:ℝ) ≤ 0.849).trans s.reduced_range.1
  le_of_mul_le_mul_right (by
    rw [s.diff_identity]
    linarith only [mul_le_mul_of_nonneg_left e h,mul_nonneg hn (sq_nonneg (gap x a b))]) s.den_pos

theorem small (s : Data x a b) : -0.004057 ≤ Data.diff x a b :=
  have h : |a-b| ≤ 0.28 := abs_le.mpr
    ⟨by linarith only [s.ac.1,s.bc.2],by linarith only [s.ac.2,s.bc.1]⟩
  have e : (a-b)^4 ≤ 0.28^4 :=
    by simpa only [Even.pow_abs (by decide : Even 4)] using! pow_le_pow_left₀ (abs_nonneg _) h 4
  by linarith only [s.quartic,e]

theorem mixed (s : Data x a b) (t : Data x c d)
    (h : 0 ≤ gap x a b) (k : gap x a b + gap x c d ≤ 0) :
    -(1/256) ≤ Data.diff x a b + Data.diff x c d :=
  have hn : gap x c d ≤ 0 := by linarith only [h,k]
  have h₂ : gap x a b ^ 2 ≤ gap x c d ^ 2 :=
    (pow_le_pow_left₀ h (show gap x a b ≤ -gap x c d by linarith only [k]) 2).trans_eq (neg_sq _)
  by linarith only [linear s h,small s,t.high_side hn,h₂,
      sq_nonneg (gap x a b - 0.02454)]

def P (x a b : ℝ) := gap x a b - 0.75 * gap x a b ^ 2 + 0.60 * (a-b)^2
def R (x a b : ℝ) := gap x a b + 0.66 * (a-b)^4

structure Pair (x a b c d : ℝ) : Prop where
  first : Data x a b
  second : Data x c d
  slope : 0 ≤ gap x a b / altitude x a b + gap x c d / altitude x c d

namespace Pair
variable (s : Pair x a b c d)
include s

theorem lim : Data.diff x a b + Data.diff x c d ≤ gap x a b + gap x c d :=
  have hm := mul_nonneg (show 0 ≤ ref x from sqrt_nonneg _) s.slope
  by unfold Data.diff; rw [mul_add,← mul_div_assoc,← mul_div_assoc] at hm; linarith only [hm]

theorem degree2 : 0 ≤ P x a b + P x c d :=
  by unfold P; linarith only [s.first.quadratic,s.second.quadratic,s.lim]

theorem degree4 : 0 ≤ R x a b + R x c d :=
  by unfold R; linarith only [s.first.quartic,s.second.quartic,s.lim]

theorem rim : a+b+c+d ≤ 513/256 + 2*x :=
  have o : 0 ≤ gap x a b ∨ 0 ≤ gap x c d :=
    or_iff_not_imp_left.mpr fun hl => le_of_not_gt fun hr =>
      s.slope.not_gt (add_neg (div_neg_of_neg_of_pos (lt_of_not_ge hl) s.first.alt_pos)
        (div_neg_of_neg_of_pos hr s.second.alt_pos))
  have lower : -(1/256) ≤ gap x a b + gap x c d :=
    if h : gap x a b + gap x c d ≤ 0 then
      o.elim (fun e => (mixed s.first s.second e h).trans s.lim)
        fun e => (mixed s.second s.first e ((add_comm _ _).trans_le h)).trans
          ((add_comm _ _).trans_le s.lim)
    else le_trans (by norm_num) (lt_of_not_ge h).le
  by unfold gap at lower; linarith only [lower]

end Pair

variable {q : ℕ} {Y : Config} {i j k l : Vertex}

theorem side (s : State Y q) (hg : Drawing.Gaps Y)
    (h : face q i j k = true) (weak : ⟪Y i,Y j⟫ < 0.475) :
    Data ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using h
  let ⟨v,w,hv,hw,hi,hj,hk,_⟩ := s.height _ _ _ ij ik jk
  have hu := s.minimal.1.2
  ⟨⟨s.edgeLo _ _ ij,weak.le⟩,
   ⟨Interval.triangle_rim s hg ij ik jk weak,s.cap _ _ (Price.different ik)⟩,
   ⟨Interval.triangle_rim s hg ((Rank.edge_swap q j i).trans ij) jk ik
      ((real_inner_comm _ _).trans_lt weak),s.cap _ _ (Price.different jk)⟩,
   Rank.Sides.shift_det (hu i) (hu j) (hu k) hv hw hi hj hk⟩

theorem paired (s : State Y q) (hg : Drawing.Gaps Y) (f : Price.Fan Y q)
    (h : face q i j k = true) (h' : face q i j l = true) (ne : k ≠ l)
    (weak : ⟪Y i,Y j⟫ < 0.475) :
    Pair ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ ⟪Y i,Y l⟫ ⟪Y j,Y l⟫ :=
  have hc := side s hg h weak
  have hd := side s hg h' weak
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using h
  let ⟨⟨_,il⟩,jl⟩ := show (edge q i j = true ∧ edge q i l = true) ∧ edge q j l = true
    from by simpa only [face,Bool.and_eq_true] using h'
  let ⟨v,w,_,hw,hi,hj,hk,le⟩ := s.height _ _ _ ij ik jk
  have hu := s.minimal.1.2
  have e := Price.Chart.slope (hu i) (hu j) hc.lpos (f.opposite h h' ne)
    (lt_trans (by norm_num) hw) hi hj hk (le weak _ il jl)
  have eq (t : Vertex) : altitude ⟪Y i,Y j⟫ ⟪Y i,Y t⟫ ⟪Y j,Y t⟫ =
      |vol (Y i) (Y j) (Y t)| / √(1-⟪Y i,Y j⟫^2) :=
    have hδ : delta ⟪Y i,Y j⟫ ⟪Y i,Y t⟫ ⟪Y j,Y t⟫ = |vol (Y i) (Y j) (Y t)|^2 :=
      (Price.Chart.delta_pos (hu i) (hu j) (hu t)).symm
    by rw [altitude,hδ,sqrt_sq (abs_nonneg _)]
  ⟨hc,hd,by
    rw [eq,eq,div_div_eq_mul_div,div_div_eq_mul_div]
    exact (mul_nonneg e (sqrt_nonneg (1-⟪Y i,Y j⟫^2))).trans_eq
      (by rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div];rfl)⟩

end T22.Moment.Rim
