import T22.ForceAmps

open scoped RealInnerProductSpace
noncomputable section
namespace T22.Force

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


open Rank.Zonal

def order1 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((atom 0 amp1m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp1m1 (a * 1) (by positivity) (w 1)))

theorem order1_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order1 a ha w).kernel x y = a * Rank.Zonal.P 1 ⟪x,y⟫ := by
  rw [← addition 1 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order1, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp1m0_eq, amp1m1_eq, c1m1,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order2 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((atom 0 amp2m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp2m1 (a * (1/3)) (by positivity) (w 1)).add
      (atom 2 amp2m2 (a * (1/12)) (by positivity) (w 2))))

theorem order2_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order2 a ha w).kernel x y = a * Rank.Zonal.P 2 ⟪x,y⟫ := by
  rw [← addition 2 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order2, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp2m0_eq, amp2m1_eq, amp2m2_eq, c2m1, c2m2,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order3 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  (((atom 0 amp3m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp3m1 (a * (1/6)) (by positivity) (w 1))).add
      ((atom 2 amp3m2 (a * (1/60)) (by positivity) (w 2)).add
      (atom 3 amp3m3 (a * (1/360)) (by positivity) (w 3))))

theorem order3_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order3 a ha w).kernel x y = a * Rank.Zonal.P 3 ⟪x,y⟫ := by
  rw [← addition 3 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order3, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp3m0_eq, amp3m1_eq, amp3m2_eq, amp3m3_eq, c3m1, c3m2, c3m3,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order4 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  (((atom 0 amp4m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp4m1 (a * (1/10)) (by positivity) (w 1))).add
      ((atom 2 amp4m2 (a * (1/180)) (by positivity) (w 2)).add
      ((atom 3 amp4m3 (a * (1/2520)) (by positivity) (w 3)).add
      (atom 4 amp4m4 (a * (1/20160)) (by positivity) (w 4)))))

theorem order4_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order4 a ha w).kernel x y = a * Rank.Zonal.P 4 ⟪x,y⟫ := by
  rw [← addition 4 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order4, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp4m0_eq, amp4m1_eq, amp4m2_eq, amp4m3_eq, amp4m4_eq, c4m1, c4m2, c4m3, c4m4,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order5 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  (((atom 0 amp5m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp5m1 (a * (1/15)) (by positivity) (w 1)).add
      (atom 2 amp5m2 (a * (1/420)) (by positivity) (w 2)))).add
      ((atom 3 amp5m3 (a * (1/10080)) (by positivity) (w 3)).add
      ((atom 4 amp5m4 (a * (1/181440)) (by positivity) (w 4)).add
      (atom 5 amp5m5 (a * (1/1814400)) (by positivity) (w 5)))))

theorem order5_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order5 a ha w).kernel x y = a * Rank.Zonal.P 5 ⟪x,y⟫ := by
  rw [← addition 5 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order5, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp5m0_eq, amp5m1_eq, amp5m2_eq, amp5m3_eq, amp5m4_eq, amp5m5_eq, c5m1, c5m2, c5m3, c5m4, c5m5,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order6 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  (((atom 0 amp6m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp6m1 (a * (1/21)) (by positivity) (w 1)).add
      (atom 2 amp6m2 (a * (1/840)) (by positivity) (w 2)))).add
      (((atom 3 amp6m3 (a * (1/30240)) (by positivity) (w 3)).add
      (atom 4 amp6m4 (a * (1/907200)) (by positivity) (w 4))).add
      ((atom 5 amp6m5 (a * (1/19958400)) (by positivity) (w 5)).add
      (atom 6 amp6m6 (a * (1/239500800)) (by positivity) (w 6)))))

theorem order6_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order6 a ha w).kernel x y = a * Rank.Zonal.P 6 ⟪x,y⟫ := by
  rw [← addition 6 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order6, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp6m0_eq, amp6m1_eq, amp6m2_eq, amp6m3_eq, amp6m4_eq, amp6m5_eq, amp6m6_eq, c6m1, c6m2, c6m3, c6m4, c6m5, c6m6,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order7 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp7m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp7m1 (a * (1/28)) (by positivity) (w 1))).add
      ((atom 2 amp7m2 (a * (1/1512)) (by positivity) (w 2)).add
      (atom 3 amp7m3 (a * (1/75600)) (by positivity) (w 3)))).add
      (((atom 4 amp7m4 (a * (1/3326400)) (by positivity) (w 4)).add
      (atom 5 amp7m5 (a * (1/119750400)) (by positivity) (w 5))).add
      ((atom 6 amp7m6 (a * (1/3113510400)) (by positivity) (w 6)).add
      (atom 7 amp7m7 (a * (1/43589145600)) (by positivity) (w 7)))))

theorem order7_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order7 a ha w).kernel x y = a * Rank.Zonal.P 7 ⟪x,y⟫ := by
  rw [← addition 7 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order7, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp7m0_eq, amp7m1_eq, amp7m2_eq, amp7m3_eq, amp7m4_eq, amp7m5_eq, amp7m6_eq, amp7m7_eq, c7m1, c7m2, c7m3, c7m4, c7m5, c7m6, c7m7,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order8 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp8m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp8m1 (a * (1/36)) (by positivity) (w 1))).add
      ((atom 2 amp8m2 (a * (1/2520)) (by positivity) (w 2)).add
      (atom 3 amp8m3 (a * (1/166320)) (by positivity) (w 3)))).add
      (((atom 4 amp8m4 (a * (1/9979200)) (by positivity) (w 4)).add
      (atom 5 amp8m5 (a * (1/518918400)) (by positivity) (w 5))).add
      ((atom 6 amp8m6 (a * (1/21794572800)) (by positivity) (w 6)).add
      ((atom 7 amp8m7 (a * (1/653837184000)) (by positivity) (w 7)).add
      (atom 8 amp8m8 (a * (1/10461394944000)) (by positivity) (w 8))))))

theorem order8_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order8 a ha w).kernel x y = a * Rank.Zonal.P 8 ⟪x,y⟫ := by
  rw [← addition 8 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order8, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp8m0_eq, amp8m1_eq, amp8m2_eq, amp8m3_eq, amp8m4_eq, amp8m5_eq, amp8m6_eq, amp8m7_eq, amp8m8_eq, c8m1, c8m2, c8m3, c8m4, c8m5, c8m6, c8m7, c8m8,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order10 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp10m0 (a * 1) (by positivity) (w 0)).add
      (atom 1 amp10m1 (a * (1/55)) (by positivity) (w 1))).add
      ((atom 2 amp10m2 (a * (1/5940)) (by positivity) (w 2)).add
      ((atom 3 amp10m3 (a * (1/617760)) (by positivity) (w 3)).add
      (atom 4 amp10m4 (a * (1/60540480)) (by positivity) (w 4))))).add
      (((atom 5 amp10m5 (a * (1/5448643200)) (by positivity) (w 5)).add
      ((atom 6 amp10m6 (a * (1/435891456000)) (by positivity) (w 6)).add
      (atom 7 amp10m7 (a * (1/29640619008000)) (by positivity) (w 7)))).add
      ((atom 8 amp10m8 (a * (1/1600593426432000)) (by positivity) (w 8)).add
      ((atom 9 amp10m9 (a * (1/60822550204416000)) (by positivity) (w 9)).add
      (atom 10 amp10m10 (a * (1/1216451004088320000)) (by positivity) (w 10))))))

theorem order10_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order10 a ha w).kernel x y = a * Rank.Zonal.P 10 ⟪x,y⟫ := by
  rw [← addition 10 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order10, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp10m0_eq, amp10m1_eq, amp10m2_eq, amp10m3_eq, amp10m4_eq, amp10m5_eq, amp10m6_eq, amp10m7_eq, amp10m8_eq, amp10m9_eq, amp10m10_eq, c10m1, c10m2, c10m3, c10m4, c10m5, c10m6, c10m7, c10m8, c10m9, c10m10,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order11 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp11m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp11m1 (a * (1/66)) (by positivity) (w 1)).add
      (atom 2 amp11m2 (a * (1/8580)) (by positivity) (w 2)))).add
      ((atom 3 amp11m3 (a * (1/1081080)) (by positivity) (w 3)).add
      ((atom 4 amp11m4 (a * (1/129729600)) (by positivity) (w 4)).add
      (atom 5 amp11m5 (a * (1/14529715200)) (by positivity) (w 5))))).add
      (((atom 6 amp11m6 (a * (1/1482030950400)) (by positivity) (w 6)).add
      ((atom 7 amp11m7 (a * (1/133382785536000)) (by positivity) (w 7)).add
      (atom 8 amp11m8 (a * (1/10137091700736000)) (by positivity) (w 8)))).add
      ((atom 9 amp11m9 (a * (1/608225502044160000)) (by positivity) (w 9)).add
      ((atom 10 amp11m10 (a * (1/25545471085854720000)) (by positivity) (w 10)).add
      (atom 11 amp11m11 (a * (1/562000363888803840000)) (by positivity) (w 11))))))

theorem order11_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order11 a ha w).kernel x y = a * Rank.Zonal.P 11 ⟪x,y⟫ := by
  rw [← addition 11 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order11, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp11m0_eq, amp11m1_eq, amp11m2_eq, amp11m3_eq, amp11m4_eq, amp11m5_eq, amp11m6_eq, amp11m7_eq, amp11m8_eq, amp11m9_eq, amp11m10_eq, amp11m11_eq, c11m1, c11m2, c11m3, c11m4, c11m5, c11m6, c11m7, c11m8, c11m9, c11m10, c11m11,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order12 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp12m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp12m1 (a * (1/78)) (by positivity) (w 1)).add
      (atom 2 amp12m2 (a * (1/12012)) (by positivity) (w 2)))).add
      ((atom 3 amp12m3 (a * (1/1801800)) (by positivity) (w 3)).add
      ((atom 4 amp12m4 (a * (1/259459200)) (by positivity) (w 4)).add
      (atom 5 amp12m5 (a * (1/35286451200)) (by positivity) (w 5))))).add
      (((atom 6 amp12m6 (a * (1/4446092851200)) (by positivity) (w 6)).add
      ((atom 7 amp12m7 (a * (1/506854585036800)) (by positivity) (w 7)).add
      (atom 8 amp12m8 (a * (1/50685458503680000)) (by positivity) (w 8)))).add
      (((atom 9 amp12m9 (a * (1/4257578514309120000)) (by positivity) (w 9)).add
      (atom 10 amp12m10 (a * (1/281000181944401920000)) (by positivity) (w 10))).add
      ((atom 11 amp12m11 (a * (1/12926008369442488320000)) (by positivity) (w 11)).add
      (atom 12 amp12m12 (a * (1/310224200866619719680000)) (by positivity) (w 12))))))

theorem order12_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order12 a ha w).kernel x y = a * Rank.Zonal.P 12 ⟪x,y⟫ := by
  rw [← addition 12 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order12, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp12m0_eq, amp12m1_eq, amp12m2_eq, amp12m3_eq, amp12m4_eq, amp12m5_eq, amp12m6_eq, amp12m7_eq, amp12m8_eq, amp12m9_eq, amp12m10_eq, amp12m11_eq, amp12m12_eq, c12m1, c12m2, c12m3, c12m4, c12m5, c12m6, c12m7, c12m8, c12m9, c12m10, c12m11, c12m12,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order13 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp13m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp13m1 (a * (1/91)) (by positivity) (w 1)).add
      (atom 2 amp13m2 (a * (1/16380)) (by positivity) (w 2)))).add
      (((atom 3 amp13m3 (a * (1/2882880)) (by positivity) (w 3)).add
      (atom 4 amp13m4 (a * (1/490089600)) (by positivity) (w 4))).add
      ((atom 5 amp13m5 (a * (1/79394515200)) (by positivity) (w 5)).add
      (atom 6 amp13m6 (a * (1/12067966310400)) (by positivity) (w 6))))).add
      (((atom 7 amp13m7 (a * (1/1689515283456000)) (by positivity) (w 7)).add
      ((atom 8 amp13m8 (a * (1/212878925715456000)) (by positivity) (w 8)).add
      (atom 9 amp13m9 (a * (1/23416681828700160000)) (by positivity) (w 9)))).add
      (((atom 10 amp13m10 (a * (1/2154334728240414720000)) (by positivity) (w 10)).add
      (atom 11 amp13m11 (a * (1/155112100433309859840000)) (by positivity) (w 11))).add
      ((atom 12 amp13m12 (a * (1/7755605021665492992000000)) (by positivity) (w 12)).add
      (atom 13 amp13m13 (a * (1/201645730563302817792000000)) (by positivity) (w 13))))))

theorem order13_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order13 a ha w).kernel x y = a * Rank.Zonal.P 13 ⟪x,y⟫ := by
  rw [← addition 13 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order13, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp13m0_eq, amp13m1_eq, amp13m2_eq, amp13m3_eq, amp13m4_eq, amp13m5_eq, amp13m6_eq, amp13m7_eq, amp13m8_eq, amp13m9_eq, amp13m10_eq, amp13m11_eq, amp13m12_eq, amp13m13_eq, c13m1, c13m2, c13m3, c13m4, c13m5, c13m6, c13m7, c13m8, c13m9, c13m10, c13m11, c13m12, c13m13,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

def order14 (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) : Support :=
  ((((atom 0 amp14m0 (a * 1) (by positivity) (w 0)).add
      ((atom 1 amp14m1 (a * (1/105)) (by positivity) (w 1)).add
      (atom 2 amp14m2 (a * (1/21840)) (by positivity) (w 2)))).add
      (((atom 3 amp14m3 (a * (1/4455360)) (by positivity) (w 3)).add
      (atom 4 amp14m4 (a * (1/882161280)) (by positivity) (w 4))).add
      ((atom 5 amp14m5 (a * (1/167610643200)) (by positivity) (w 5)).add
      (atom 6 amp14m6 (a * (1/30169915776000)) (by positivity) (w 6))))).add
      ((((atom 7 amp14m7 (a * (1/5068545850368000)) (by positivity) (w 7)).add
      (atom 8 amp14m8 (a * (1/780556060956672000)) (by positivity) (w 8))).add
      ((atom 9 amp14m9 (a * (1/107716736412020736000)) (by positivity) (w 9)).add
      (atom 10 amp14m10 (a * (1/12926008369442488320000)) (by positivity) (w 10)))).add
      (((atom 11 amp14m11 (a * (1/1292600836944248832000000)) (by positivity) (w 11)).add
      (atom 12 amp14m12 (a * (1/100822865281651408896000000)) (by positivity) (w 12))).add
      ((atom 13 amp14m13 (a * (1/5444434725209176080384000000)) (by positivity) (w 13)).add
      (atom 14 amp14m14 (a * (1/152444172305856930250752000000)) (by positivity) (w 14))))))

theorem order14_eq (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ → ℝ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (order14 a ha w).kernel x y = a * Rank.Zonal.P 14 ⟪x,y⟫ := by
  rw [← addition 14 (show x 0 ∈ Set.Icc (-1:ℝ) 1 by
    exact abs_le.mp ((PiLp.norm_apply_le x 0).trans_eq hx)) (y 0)]
  simp only [order14, kernel_add, kernel_atom, S, Nat.reduceAdd, phase_as_Q hx hy, amp14m0_eq, amp14m1_eq, amp14m2_eq, amp14m3_eq, amp14m4_eq, amp14m5_eq, amp14m6_eq, amp14m7_eq, amp14m8_eq, amp14m9_eq, amp14m10_eq, amp14m11_eq, amp14m12_eq, amp14m13_eq, amp14m14_eq, c14m1, c14m2, c14m3, c14m4, c14m5, c14m6, c14m7, c14m8, c14m9, c14m10, c14m11, c14m12, c14m13, c14m14,
    show Q 0 (x 0) (y 0) ⟪x,y⟫ = 1 from rfl]
  ring

end T22.Force
