import T22.MomentMinor
import T22.PriceFrame

/-! Section 7.2. Work with the unnormalized gap D = 1+x-u-v.
The distance g to the diagonal plane and its reference height g₀
turn the two-face support inequality into polynomial inequalities. -/
noncomputable section
namespace T22.Moment.Rim
open Real
open scoped RealInnerProductSpace

def gap (x a b : ℝ) := 1+x-a-b
def ref (x : ℝ) := √((1-x)/2)
def delta (x a b : ℝ) := Minor.Δ x a b
def altitude (x a b : ℝ) := √(delta x a b)/√(1-x^2)
def reduced (x a b : ℝ) := (a+b+1+x)/(2*(1+x))
def offset (x a b : ℝ) := (a-b)^2/(2*(1-x))

structure Data (x a b : ℝ) : Prop where
  ab : x ∈ Set.Icc (0.334978:ℝ) 0.475
  ac : a ∈ Set.Icc (0.515:ℝ) 0.795
  bc : b ∈ Set.Icc (0.515:ℝ) 0.795
  det : 0 ≤ Rank.Sides.det (0.817^2) x a b

namespace Data
variable {x a b : ℝ} (s : Data x a b)
include s

theorem rpos : 0 < 1-x := by linarith only [s.ab.2]
theorem lpos : 0 < 1+x := by linarith only [s.ab.1]
theorem pos : 0 < 1-x^2 := by nlinarith only [s.ab.1,s.ab.2]
theorem det_pos : 0 < delta x a b :=
  lt_of_lt_of_le (by norm_num) (Minor.inserted s.ab s.ac s.bc)

theorem alt_pos : 0 < altitude x a b :=
  div_pos (sqrt_pos.mpr s.det_pos) (sqrt_pos.mpr s.pos)

theorem alt_sq : altitude x a b ^ 2 = delta x a b / (1-x^2) :=
  by rw [altitude,div_pow,sq_sqrt s.det_pos.le,sq_sqrt s.pos.le]

theorem ref_sq : ref x ^ 2 = (1-x)/2 := sq_sqrt (half_pos s.rpos).le

theorem identity :
    altitude x a b ^ 2 - ref x ^ 2 =
      reduced x a b * gap x a b - offset x a b :=
  have hp := s.pos
  have hl := s.lpos
  have hr := s.rpos
  by
    rw [s.alt_sq,s.ref_sq,delta,Minor.Δ,reduced,gap,offset]
    field_simp
    ring

theorem perpendicular : altitude x a b ^ 2 =
    1 - (a+b)^2/(2*(1+x)) - offset x a b :=
  have hp := s.pos
  have hl := s.lpos
  have hr := s.rpos
  by
    rw [s.alt_sq,delta,Minor.Δ,offset]
    field_simp
    ring

theorem reduced_range : 0.849 ≤ reduced x a b ∧ reduced x a b ≤ 1.1 :=
  have hp := mul_pos zero_lt_two s.lpos
  ⟨(le_div_iff₀ hp).mpr (by linarith only [s.ac.1,s.bc.1,s.ab.2]),
   (div_le_iff₀ hp).mpr (by linarith only [s.ac.2,s.bc.2,s.ab.1])⟩

theorem ref_range : 0.512 ≤ ref x ∧ ref x ≤ 0.577 :=
  ⟨le_of_sq_le_sq (by rw [s.ref_sq]; linarith only [s.ab.2]) (sqrt_nonneg _),
   le_of_sq_le_sq (by rw [s.ref_sq]; linarith only [s.ab.1]) (by norm_num)⟩

theorem offset_sq : (2*(1-x))*offset x a b = (a-b)^2 :=
  mul_div_cancel₀ _ (mul_pos zero_lt_two s.rpos).ne'

theorem offset_range : 0 ≤ offset x a b ∧ offset x a b ≤ 0.075 :=
  have h : |a-b| ≤ 0.28 := abs_le.mpr
    ⟨by linarith only [s.ac.1,s.bc.2],by linarith only [s.ac.2,s.bc.1]⟩
  ⟨div_nonneg (sq_nonneg _) (mul_pos zero_lt_two s.rpos).le,
    (div_le_iff₀ (mul_pos zero_lt_two s.rpos)).mpr (by
      linarith only [sq_le_sq.mpr (h.trans_eq (abs_of_nonneg (by norm_num)).symm),s.ab.2])⟩

theorem alt_upper : altitude x a b ≤ 0.801 :=
  have h : 0.359 ≤ (a+b)^2/(2*(1+x)) :=
    (le_div_iff₀ (mul_pos zero_lt_two s.lpos)).mpr
      (by linarith only [s.ab.2,sq_nonneg (a+b-1.03),s.ac.1,s.bc.1])
  le_of_sq_le_sq (by linarith only [s.perpendicular,h,s.offset_range.1]) (by norm_num)

theorem alt_lower (hd : 0 ≤ gap x a b) : 0.433 ≤ altitude x a b :=
  have h := mul_nonneg ((by norm_num : (0:ℝ) ≤ 0.849).trans s.reduced_range.1) hd
  le_of_sq_le_sq (by linarith only [h,s.identity,s.ref_sq,s.ab.2,s.offset_range.2]) s.alt_pos.le

theorem slope_sq : gap x a b ^ 2 ≤ (0.558 * altitude x a b)^2 :=
  have e : (1+x) * Rank.Sides.det (0.817^2) x a b =
      (1+x-2*0.817^2) * delta x a b - 0.817^2 * (1-x) * gap x a b ^ 2 :=
    by unfold Rank.Sides.det delta Minor.Δ gap;ring
  have h : delta x a b = (1-x)*(1+x)*altitude x a b^2 :=
    by rw [s.alt_sq,show (1-x)*(1+x)=1-x^2 by ring,mul_div_cancel₀ _ s.pos.ne']
  have hu : (1+x-2*0.817^2)*(1+x) ≤ 0.817^2 * 0.558^2 :=
    (mul_le_mul (show 1+x-2*0.817^2 ≤ 0.140022 by linarith only [s.ab.2])
      (show 1+x ≤ 1.475 by linarith only [s.ab.2]) s.lpos.le (by norm_num)).trans (by norm_num)
  have ht := mul_le_mul_of_nonneg_right hu (mul_nonneg s.rpos.le (sq_nonneg (altitude x a b)))
  have hf := mul_nonneg s.lpos.le s.det
  le_of_mul_le_mul_left
    (by rw [e,h] at hf; linarith only [hf,ht] :
      0.817^2*(1-x)*gap x a b^2 ≤ 0.817^2*(1-x)*(0.558 * altitude x a b)^2)
    (mul_pos (by norm_num) s.rpos)

def denom (x a b : ℝ) := altitude x a b * (altitude x a b + ref x)
def diff (x a b : ℝ) := gap x a b - ref x * gap x a b / altitude x a b

theorem den_pos : 0 < denom x a b :=
  mul_pos s.alt_pos (add_pos_of_pos_of_nonneg s.alt_pos (sqrt_nonneg _))

theorem den_upper : denom x a b ≤ 0.801*(0.801+0.577) :=
  mul_le_mul s.alt_upper (add_le_add s.alt_upper s.ref_range.2)
    (add_nonneg s.alt_pos.le (sqrt_nonneg _)) (by norm_num)

theorem den_lower (h : 0 ≤ gap x a b) : 0.433 * (0.433+0.512) ≤ denom x a b :=
  mul_le_mul (s.alt_lower h) (add_le_add (s.alt_lower h) s.ref_range.1)
    (by norm_num) s.alt_pos.le

theorem diff_identity : diff x a b * denom x a b =
    reduced x a b * gap x a b ^ 2 - gap x a b * offset x a b :=
  have h := s.alt_pos
  by
    unfold diff denom
    field_simp
    linear_combination gap x a b * s.identity

theorem high_side (h : gap x a b ≤ 0) :
    0.75 * gap x a b ^ 2 ≤ diff x a b :=
  have hu : 0.75 * denom x a b ≤ reduced x a b :=
    by linarith only [s.den_upper,s.reduced_range.1]
  le_of_mul_le_mul_right (by
    rw [s.diff_identity]
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (gap x a b)),
      mul_nonpos_of_nonpos_of_nonneg h s.offset_range.1]) s.den_pos

theorem quadratic : 0.75 * gap x a b ^ 2 - 0.60 * (a-b)^2 ≤ diff x a b :=
  if h : gap x a b ≤ 0 then (sub_le_self _ (by positivity)).trans (s.high_side h)
  else
    have hu : 0.75 * denom x a b ≤ reduced x a b :=
      by linarith only [s.den_upper,s.reduced_range.1]
    have hd := le_of_sq_le_sq s.slope_sq (mul_pos (by norm_num) s.alt_pos).le
    have hm : 0.558 ≤ 0.60 * (2*(1-x)) * (altitude x a b + ref x) :=
      have a₁ : 0.60 * (2*(1-0.475)) ≤ 0.60 * (2*(1-x)) := by linarith only [s.ab.2]
      (by norm_num : (0.558:ℝ) ≤ 0.60*(2*(1-0.475))*(0.433+0.512)).trans
        (mul_le_mul a₁ (add_le_add (s.alt_lower (lt_of_not_ge h).le) s.ref_range.1)
          (by norm_num) (mul_nonneg (by norm_num) (mul_pos zero_lt_two s.rpos).le))
    have hh := hd.trans (mul_le_mul_of_nonneg_right hm s.alt_pos.le)
    le_of_mul_le_mul_right (by
      rw [s.diff_identity,← s.offset_sq]
      have hz := mul_le_mul_of_nonneg_right hu (sq_nonneg (gap x a b))
      have hy := mul_le_mul_of_nonneg_right hh s.offset_range.1
      unfold denom at hz ⊢
      linarith only [hz,hy]) s.den_pos

theorem quartic : -(0.66 * (a-b)^4) ≤ diff x a b :=
  if h : gap x a b ≤ 0 then
    (neg_nonpos.mpr (by positivity)).trans ((by positivity : (0:ℝ) ≤ 0.75 * gap x a b^2).trans
      (s.high_side h))
  else
    have hd : 0 < reduced x a b := lt_of_lt_of_le (by norm_num) s.reduced_range.1
    have hl : 1 ≤ 4 * reduced x a b * denom x a b * 0.66 * (2*(1-x))^2 :=
      have p : 1.05 ≤ 2*(1-x) := by linarith only [s.ab.2]
      have q := mul_le_mul (mul_le_mul_of_nonneg_left s.reduced_range.1
        (by norm_num : (0:ℝ) ≤ 4)) (s.den_lower (lt_of_not_ge h).le)
          (by norm_num) (mul_nonneg (by norm_num) hd.le)
      (by norm_num : (1:ℝ) ≤ 4*0.849*(0.433*(0.433+0.512))*0.66*1.05^2).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right q (by norm_num))
          (pow_le_pow_left₀ (by norm_num) p _) (sq_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd.le) s.den_pos.le) (by norm_num)))
    have e : (a-b)^4 = (2*(1-x))^2 * offset x a b ^ 2 :=
      by rw [← mul_pow,s.offset_sq]; ring
    le_of_mul_le_mul_right
      (le_of_mul_le_mul_left (by
        rw [s.diff_identity,e]
        linarith only [sq_nonneg (2 * reduced x a b * gap x a b - offset x a b),
          mul_le_mul_of_nonneg_right hl (sq_nonneg (offset x a b))])
        (mul_pos (by norm_num : (0:ℝ)<4) hd)) s.den_pos

end Data
end T22.Moment.Rim
