import T22.ForceComplete

open scoped RealInnerProductSpace
noncomputable section
namespace T22.Force

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


open Rank.Zonal

theorem phase_as_Q {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (k : ℕ) :
    phase k x y = Q k (x 0) (y 0) ⟪x,y⟫ := by
  induction k using Nat.twoStepInduction with
  | zero => exact phase_zero _ _
  | one => rw [phase_one, Q, inner_xyz, planar]; ring
  | more k hi hj => rw [phase_rec_unit hx hy, Q_step, hi, hj,
      show planar x y = ⟪x,y⟫ - x 0 * y 0 by rw [inner_xyz, planar]; ring]

theorem kernel_add (s t : Support) (x y : V) :
    (s.add t).kernel x y = s.kernel x y + t.kernel x y := rfl
theorem kernel_atom (m : ℕ) (f : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (w : ℝ → ℝ) (x y : V) :
    (atom m f d hd w).kernel x y = d * (f (x 0) * f (y 0) * phase m x y) := rfl

theorem raise {n k : ℕ} (h : k ≤ n) (x : ℝ) :
    D (n+1) (k+1) x = ((n:ℝ)+k+1) * D n k x + x * D n (k+1) x :=
  raise_eq h x

theorem ratio {n k : ℕ} (h : k < n) : coef n (k+1) = coef n k / μ n k :=
  (eq_div_iff (μ_pos h).ne').mpr (coef_step h)

def amp0m0 (x : ℝ) : ℝ := 1*x^0
theorem amp0m0_eq (x : ℝ) : D 0 0 x = amp0m0 x := by
  simpa [amp0m0, Rank.Zonal.P] using (leg0 x)
theorem c0m0 : coef 0 0 = 1 := by simp [coef]

def amp1m0 (x : ℝ) : ℝ := 1*x^1
theorem amp1m0_eq (x : ℝ) : D 1 0 x = amp1m0 x := by
  simpa [amp1m0, Rank.Zonal.P] using (leg1 x)
theorem c1m0 : coef 1 0 = 1 := by simp [coef]

def amp1m1 (x : ℝ) : ℝ := 1*x^0
theorem amp1m1_eq (x : ℝ) : D 1 1 x = amp1m1 x := by
  rw [raise (show 0 ≤ 0 by decide), amp0m0_eq, D_hi (show 0 < 1 by decide), amp0m0, amp1m1]
  ring
theorem c1m1 : coef 1 1 = (1/2) := by norm_num [ratio (show 0 < 1 by decide), c1m0, μ]

def amp2m0 (x : ℝ) : ℝ := (-1/2)*x^0 + (3/2)*x^2
theorem amp2m0_eq (x : ℝ) : D 2 0 x = amp2m0 x := by
  simpa [amp2m0, Rank.Zonal.P] using (leg2 x)
theorem c2m0 : coef 2 0 = 1 := by simp [coef]

def amp2m1 (x : ℝ) : ℝ := 3*x^1
theorem amp2m1_eq (x : ℝ) : D 2 1 x = amp2m1 x := by
  rw [raise (show 0 ≤ 1 by decide), amp1m0_eq, amp1m1_eq, amp1m1, amp1m0, amp2m1]
  ring
theorem c2m1 : coef 2 1 = (1/6) := by norm_num [ratio (show 0 < 2 by decide), c2m0, μ]

def amp2m2 (x : ℝ) : ℝ := 3*x^0
theorem amp2m2_eq (x : ℝ) : D 2 2 x = amp2m2 x := by
  rw [raise (show 1 ≤ 1 by decide), amp1m1_eq, D_hi (show 1 < 2 by decide), amp1m1, amp2m2]
  ring
theorem c2m2 : coef 2 2 = (1/24) := by norm_num [ratio (show 1 < 2 by decide), c2m1, μ]

def amp3m0 (x : ℝ) : ℝ := (-3/2)*x^1 + (5/2)*x^3
theorem amp3m0_eq (x : ℝ) : D 3 0 x = amp3m0 x := by
  simpa [amp3m0, Rank.Zonal.P] using (leg3 x)
theorem c3m0 : coef 3 0 = 1 := by simp [coef]

def amp3m1 (x : ℝ) : ℝ := (-3/2)*x^0 + (15/2)*x^2
theorem amp3m1_eq (x : ℝ) : D 3 1 x = amp3m1 x := by
  rw [raise (show 0 ≤ 2 by decide), amp2m0_eq, amp2m1_eq, amp2m1, amp2m0, amp3m1]
  ring
theorem c3m1 : coef 3 1 = (1/12) := by norm_num [ratio (show 0 < 3 by decide), c3m0, μ]

def amp3m2 (x : ℝ) : ℝ := 15*x^1
theorem amp3m2_eq (x : ℝ) : D 3 2 x = amp3m2 x := by
  rw [raise (show 1 ≤ 2 by decide), amp2m1_eq, amp2m2_eq, amp2m2, amp2m1, amp3m2]
  ring
theorem c3m2 : coef 3 2 = (1/120) := by norm_num [ratio (show 1 < 3 by decide), c3m1, μ]

def amp3m3 (x : ℝ) : ℝ := 15*x^0
theorem amp3m3_eq (x : ℝ) : D 3 3 x = amp3m3 x := by
  rw [raise (show 2 ≤ 2 by decide), amp2m2_eq, D_hi (show 2 < 3 by decide), amp2m2, amp3m3]
  ring
theorem c3m3 : coef 3 3 = (1/720) := by norm_num [ratio (show 2 < 3 by decide), c3m2, μ]

def amp4m0 (x : ℝ) : ℝ := (3/8)*x^0 + (-15/4)*x^2 + (35/8)*x^4
theorem amp4m0_eq (x : ℝ) : D 4 0 x = amp4m0 x := by
  simpa [amp4m0, Rank.Zonal.P] using (leg4 x)
theorem c4m0 : coef 4 0 = 1 := by simp [coef]

def amp4m1 (x : ℝ) : ℝ := (-15/2)*x^1 + (35/2)*x^3
theorem amp4m1_eq (x : ℝ) : D 4 1 x = amp4m1 x := by
  rw [raise (show 0 ≤ 3 by decide), amp3m0_eq, amp3m1_eq, amp3m1, amp3m0, amp4m1]
  ring
theorem c4m1 : coef 4 1 = (1/20) := by norm_num [ratio (show 0 < 4 by decide), c4m0, μ]

def amp4m2 (x : ℝ) : ℝ := (-15/2)*x^0 + (105/2)*x^2
theorem amp4m2_eq (x : ℝ) : D 4 2 x = amp4m2 x := by
  rw [raise (show 1 ≤ 3 by decide), amp3m1_eq, amp3m2_eq, amp3m2, amp3m1, amp4m2]
  ring
theorem c4m2 : coef 4 2 = (1/360) := by norm_num [ratio (show 1 < 4 by decide), c4m1, μ]

def amp4m3 (x : ℝ) : ℝ := 105*x^1
theorem amp4m3_eq (x : ℝ) : D 4 3 x = amp4m3 x := by
  rw [raise (show 2 ≤ 3 by decide), amp3m2_eq, amp3m3_eq, amp3m3, amp3m2, amp4m3]
  ring
theorem c4m3 : coef 4 3 = (1/5040) := by norm_num [ratio (show 2 < 4 by decide), c4m2, μ]

def amp4m4 (x : ℝ) : ℝ := 105*x^0
theorem amp4m4_eq (x : ℝ) : D 4 4 x = amp4m4 x := by
  rw [raise (show 3 ≤ 3 by decide), amp3m3_eq, D_hi (show 3 < 4 by decide), amp3m3, amp4m4]
  ring
theorem c4m4 : coef 4 4 = (1/40320) := by norm_num [ratio (show 3 < 4 by decide), c4m3, μ]

def amp5m0 (x : ℝ) : ℝ := (15/8)*x^1 + (-35/4)*x^3 + (63/8)*x^5
theorem amp5m0_eq (x : ℝ) : D 5 0 x = amp5m0 x := by
  simpa [amp5m0, Rank.Zonal.P] using (leg5 x)
theorem c5m0 : coef 5 0 = 1 := by simp [coef]

def amp5m1 (x : ℝ) : ℝ := (15/8)*x^0 + (-105/4)*x^2 + (315/8)*x^4
theorem amp5m1_eq (x : ℝ) : D 5 1 x = amp5m1 x := by
  rw [raise (show 0 ≤ 4 by decide), amp4m0_eq, amp4m1_eq, amp4m1, amp4m0, amp5m1]
  ring
theorem c5m1 : coef 5 1 = (1/30) := by norm_num [ratio (show 0 < 5 by decide), c5m0, μ]

def amp5m2 (x : ℝ) : ℝ := (-105/2)*x^1 + (315/2)*x^3
theorem amp5m2_eq (x : ℝ) : D 5 2 x = amp5m2 x := by
  rw [raise (show 1 ≤ 4 by decide), amp4m1_eq, amp4m2_eq, amp4m2, amp4m1, amp5m2]
  ring
theorem c5m2 : coef 5 2 = (1/840) := by norm_num [ratio (show 1 < 5 by decide), c5m1, μ]

def amp5m3 (x : ℝ) : ℝ := (-105/2)*x^0 + (945/2)*x^2
theorem amp5m3_eq (x : ℝ) : D 5 3 x = amp5m3 x := by
  rw [raise (show 2 ≤ 4 by decide), amp4m2_eq, amp4m3_eq, amp4m3, amp4m2, amp5m3]
  ring
theorem c5m3 : coef 5 3 = (1/20160) := by norm_num [ratio (show 2 < 5 by decide), c5m2, μ]

def amp5m4 (x : ℝ) : ℝ := 945*x^1
theorem amp5m4_eq (x : ℝ) : D 5 4 x = amp5m4 x := by
  rw [raise (show 3 ≤ 4 by decide), amp4m3_eq, amp4m4_eq, amp4m4, amp4m3, amp5m4]
  ring
theorem c5m4 : coef 5 4 = (1/362880) := by norm_num [ratio (show 3 < 5 by decide), c5m3, μ]

def amp5m5 (x : ℝ) : ℝ := 945*x^0
theorem amp5m5_eq (x : ℝ) : D 5 5 x = amp5m5 x := by
  rw [raise (show 4 ≤ 4 by decide), amp4m4_eq, D_hi (show 4 < 5 by decide), amp4m4, amp5m5]
  ring
theorem c5m5 : coef 5 5 = (1/3628800) := by norm_num [ratio (show 4 < 5 by decide), c5m4, μ]

def amp6m0 (x : ℝ) : ℝ := (-5/16)*x^0 + (105/16)*x^2 + (-315/16)*x^4 + (231/16)*x^6
theorem amp6m0_eq (x : ℝ) : D 6 0 x = amp6m0 x := by
  simpa [amp6m0, Rank.Zonal.P] using (leg6 x)
theorem c6m0 : coef 6 0 = 1 := by simp [coef]

def amp6m1 (x : ℝ) : ℝ := (105/8)*x^1 + (-315/4)*x^3 + (693/8)*x^5
theorem amp6m1_eq (x : ℝ) : D 6 1 x = amp6m1 x := by
  rw [raise (show 0 ≤ 5 by decide), amp5m0_eq, amp5m1_eq, amp5m1, amp5m0, amp6m1]
  ring
theorem c6m1 : coef 6 1 = (1/42) := by norm_num [ratio (show 0 < 6 by decide), c6m0, μ]

def amp6m2 (x : ℝ) : ℝ := (105/8)*x^0 + (-945/4)*x^2 + (3465/8)*x^4
theorem amp6m2_eq (x : ℝ) : D 6 2 x = amp6m2 x := by
  rw [raise (show 1 ≤ 5 by decide), amp5m1_eq, amp5m2_eq, amp5m2, amp5m1, amp6m2]
  ring
theorem c6m2 : coef 6 2 = (1/1680) := by norm_num [ratio (show 1 < 6 by decide), c6m1, μ]

def amp6m3 (x : ℝ) : ℝ := (-945/2)*x^1 + (3465/2)*x^3
theorem amp6m3_eq (x : ℝ) : D 6 3 x = amp6m3 x := by
  rw [raise (show 2 ≤ 5 by decide), amp5m2_eq, amp5m3_eq, amp5m3, amp5m2, amp6m3]
  ring
theorem c6m3 : coef 6 3 = (1/60480) := by norm_num [ratio (show 2 < 6 by decide), c6m2, μ]

def amp6m4 (x : ℝ) : ℝ := (-945/2)*x^0 + (10395/2)*x^2
theorem amp6m4_eq (x : ℝ) : D 6 4 x = amp6m4 x := by
  rw [raise (show 3 ≤ 5 by decide), amp5m3_eq, amp5m4_eq, amp5m4, amp5m3, amp6m4]
  ring
theorem c6m4 : coef 6 4 = (1/1814400) := by norm_num [ratio (show 3 < 6 by decide), c6m3, μ]

def amp6m5 (x : ℝ) : ℝ := 10395*x^1
theorem amp6m5_eq (x : ℝ) : D 6 5 x = amp6m5 x := by
  rw [raise (show 4 ≤ 5 by decide), amp5m4_eq, amp5m5_eq, amp5m5, amp5m4, amp6m5]
  ring
theorem c6m5 : coef 6 5 = (1/39916800) := by norm_num [ratio (show 4 < 6 by decide), c6m4, μ]

def amp6m6 (x : ℝ) : ℝ := 10395*x^0
theorem amp6m6_eq (x : ℝ) : D 6 6 x = amp6m6 x := by
  rw [raise (show 5 ≤ 5 by decide), amp5m5_eq, D_hi (show 5 < 6 by decide), amp5m5, amp6m6]
  ring
theorem c6m6 : coef 6 6 = (1/479001600) := by norm_num [ratio (show 5 < 6 by decide), c6m5, μ]

def amp7m0 (x : ℝ) : ℝ := (-35/16)*x^1 + (315/16)*x^3 + (-693/16)*x^5 + (429/16)*x^7
theorem amp7m0_eq (x : ℝ) : D 7 0 x = amp7m0 x := by
  simpa [amp7m0, Rank.Zonal.P] using (leg7 x)
theorem c7m0 : coef 7 0 = 1 := by simp [coef]

def amp7m1 (x : ℝ) : ℝ := (-35/16)*x^0 + (945/16)*x^2 + (-3465/16)*x^4 + (3003/16)*x^6
theorem amp7m1_eq (x : ℝ) : D 7 1 x = amp7m1 x := by
  rw [raise (show 0 ≤ 6 by decide), amp6m0_eq, amp6m1_eq, amp6m1, amp6m0, amp7m1]
  ring
theorem c7m1 : coef 7 1 = (1/56) := by norm_num [ratio (show 0 < 7 by decide), c7m0, μ]

def amp7m2 (x : ℝ) : ℝ := (945/8)*x^1 + (-3465/4)*x^3 + (9009/8)*x^5
theorem amp7m2_eq (x : ℝ) : D 7 2 x = amp7m2 x := by
  rw [raise (show 1 ≤ 6 by decide), amp6m1_eq, amp6m2_eq, amp6m2, amp6m1, amp7m2]
  ring
theorem c7m2 : coef 7 2 = (1/3024) := by norm_num [ratio (show 1 < 7 by decide), c7m1, μ]

def amp7m3 (x : ℝ) : ℝ := (945/8)*x^0 + (-10395/4)*x^2 + (45045/8)*x^4
theorem amp7m3_eq (x : ℝ) : D 7 3 x = amp7m3 x := by
  rw [raise (show 2 ≤ 6 by decide), amp6m2_eq, amp6m3_eq, amp6m3, amp6m2, amp7m3]
  ring
theorem c7m3 : coef 7 3 = (1/151200) := by norm_num [ratio (show 2 < 7 by decide), c7m2, μ]

def amp7m4 (x : ℝ) : ℝ := (-10395/2)*x^1 + (45045/2)*x^3
theorem amp7m4_eq (x : ℝ) : D 7 4 x = amp7m4 x := by
  rw [raise (show 3 ≤ 6 by decide), amp6m3_eq, amp6m4_eq, amp6m4, amp6m3, amp7m4]
  ring
theorem c7m4 : coef 7 4 = (1/6652800) := by norm_num [ratio (show 3 < 7 by decide), c7m3, μ]

def amp7m5 (x : ℝ) : ℝ := (-10395/2)*x^0 + (135135/2)*x^2
theorem amp7m5_eq (x : ℝ) : D 7 5 x = amp7m5 x := by
  rw [raise (show 4 ≤ 6 by decide), amp6m4_eq, amp6m5_eq, amp6m5, amp6m4, amp7m5]
  ring
theorem c7m5 : coef 7 5 = (1/239500800) := by norm_num [ratio (show 4 < 7 by decide), c7m4, μ]

def amp7m6 (x : ℝ) : ℝ := 135135*x^1
theorem amp7m6_eq (x : ℝ) : D 7 6 x = amp7m6 x := by
  rw [raise (show 5 ≤ 6 by decide), amp6m5_eq, amp6m6_eq, amp6m6, amp6m5, amp7m6]
  ring
theorem c7m6 : coef 7 6 = (1/6227020800) := by norm_num [ratio (show 5 < 7 by decide), c7m5, μ]

def amp7m7 (x : ℝ) : ℝ := 135135*x^0
theorem amp7m7_eq (x : ℝ) : D 7 7 x = amp7m7 x := by
  rw [raise (show 6 ≤ 6 by decide), amp6m6_eq, D_hi (show 6 < 7 by decide), amp6m6, amp7m7]
  ring
theorem c7m7 : coef 7 7 = (1/87178291200) := by norm_num [ratio (show 6 < 7 by decide), c7m6, μ]

def amp8m0 (x : ℝ) : ℝ := (35/128)*x^0 + (-315/32)*x^2 + (3465/64)*x^4 + (-3003/32)*x^6 + (6435/128)*x^8
theorem amp8m0_eq (x : ℝ) : D 8 0 x = amp8m0 x := by
  simpa [amp8m0, Rank.Zonal.P] using (leg8 x)
theorem c8m0 : coef 8 0 = 1 := by simp [coef]

def amp8m1 (x : ℝ) : ℝ := (-315/16)*x^1 + (3465/16)*x^3 + (-9009/16)*x^5 + (6435/16)*x^7
theorem amp8m1_eq (x : ℝ) : D 8 1 x = amp8m1 x := by
  rw [raise (show 0 ≤ 7 by decide), amp7m0_eq, amp7m1_eq, amp7m1, amp7m0, amp8m1]
  ring
theorem c8m1 : coef 8 1 = (1/72) := by norm_num [ratio (show 0 < 8 by decide), c8m0, μ]

def amp8m2 (x : ℝ) : ℝ := (-315/16)*x^0 + (10395/16)*x^2 + (-45045/16)*x^4 + (45045/16)*x^6
theorem amp8m2_eq (x : ℝ) : D 8 2 x = amp8m2 x := by
  rw [raise (show 1 ≤ 7 by decide), amp7m1_eq, amp7m2_eq, amp7m2, amp7m1, amp8m2]
  ring
theorem c8m2 : coef 8 2 = (1/5040) := by norm_num [ratio (show 1 < 8 by decide), c8m1, μ]

def amp8m3 (x : ℝ) : ℝ := (10395/8)*x^1 + (-45045/4)*x^3 + (135135/8)*x^5
theorem amp8m3_eq (x : ℝ) : D 8 3 x = amp8m3 x := by
  rw [raise (show 2 ≤ 7 by decide), amp7m2_eq, amp7m3_eq, amp7m3, amp7m2, amp8m3]
  ring
theorem c8m3 : coef 8 3 = (1/332640) := by norm_num [ratio (show 2 < 8 by decide), c8m2, μ]

def amp8m4 (x : ℝ) : ℝ := (10395/8)*x^0 + (-135135/4)*x^2 + (675675/8)*x^4
theorem amp8m4_eq (x : ℝ) : D 8 4 x = amp8m4 x := by
  rw [raise (show 3 ≤ 7 by decide), amp7m3_eq, amp7m4_eq, amp7m4, amp7m3, amp8m4]
  ring
theorem c8m4 : coef 8 4 = (1/19958400) := by norm_num [ratio (show 3 < 8 by decide), c8m3, μ]

def amp8m5 (x : ℝ) : ℝ := (-135135/2)*x^1 + (675675/2)*x^3
theorem amp8m5_eq (x : ℝ) : D 8 5 x = amp8m5 x := by
  rw [raise (show 4 ≤ 7 by decide), amp7m4_eq, amp7m5_eq, amp7m5, amp7m4, amp8m5]
  ring
theorem c8m5 : coef 8 5 = (1/1037836800) := by norm_num [ratio (show 4 < 8 by decide), c8m4, μ]

def amp8m6 (x : ℝ) : ℝ := (-135135/2)*x^0 + (2027025/2)*x^2
theorem amp8m6_eq (x : ℝ) : D 8 6 x = amp8m6 x := by
  rw [raise (show 5 ≤ 7 by decide), amp7m5_eq, amp7m6_eq, amp7m6, amp7m5, amp8m6]
  ring
theorem c8m6 : coef 8 6 = (1/43589145600) := by norm_num [ratio (show 5 < 8 by decide), c8m5, μ]

def amp8m7 (x : ℝ) : ℝ := 2027025*x^1
theorem amp8m7_eq (x : ℝ) : D 8 7 x = amp8m7 x := by
  rw [raise (show 6 ≤ 7 by decide), amp7m6_eq, amp7m7_eq, amp7m7, amp7m6, amp8m7]
  ring
theorem c8m7 : coef 8 7 = (1/1307674368000) := by norm_num [ratio (show 6 < 8 by decide), c8m6, μ]

def amp8m8 (x : ℝ) : ℝ := 2027025*x^0
theorem amp8m8_eq (x : ℝ) : D 8 8 x = amp8m8 x := by
  rw [raise (show 7 ≤ 7 by decide), amp7m7_eq, D_hi (show 7 < 8 by decide), amp7m7, amp8m8]
  ring
theorem c8m8 : coef 8 8 = (1/20922789888000) := by norm_num [ratio (show 7 < 8 by decide), c8m7, μ]

def amp9m0 (x : ℝ) : ℝ := (315/128)*x^1 + (-1155/32)*x^3 + (9009/64)*x^5 + (-6435/32)*x^7 + (12155/128)*x^9
theorem amp9m0_eq (x : ℝ) : D 9 0 x = amp9m0 x := by
  simpa [amp9m0, Rank.Zonal.P] using (leg9 x)
theorem c9m0 : coef 9 0 = 1 := by simp [coef]

def amp9m1 (x : ℝ) : ℝ := (315/128)*x^0 + (-3465/32)*x^2 + (45045/64)*x^4 + (-45045/32)*x^6 + (109395/128)*x^8
theorem amp9m1_eq (x : ℝ) : D 9 1 x = amp9m1 x := by
  rw [raise (show 0 ≤ 8 by decide), amp8m0_eq, amp8m1_eq, amp8m1, amp8m0, amp9m1]
  ring
theorem c9m1 : coef 9 1 = (1/90) := by norm_num [ratio (show 0 < 9 by decide), c9m0, μ]

def amp9m2 (x : ℝ) : ℝ := (-3465/16)*x^1 + (45045/16)*x^3 + (-135135/16)*x^5 + (109395/16)*x^7
theorem amp9m2_eq (x : ℝ) : D 9 2 x = amp9m2 x := by
  rw [raise (show 1 ≤ 8 by decide), amp8m1_eq, amp8m2_eq, amp8m2, amp8m1, amp9m2]
  ring
theorem c9m2 : coef 9 2 = (1/7920) := by norm_num [ratio (show 1 < 9 by decide), c9m1, μ]

def amp9m3 (x : ℝ) : ℝ := (-3465/16)*x^0 + (135135/16)*x^2 + (-675675/16)*x^4 + (765765/16)*x^6
theorem amp9m3_eq (x : ℝ) : D 9 3 x = amp9m3 x := by
  rw [raise (show 2 ≤ 8 by decide), amp8m2_eq, amp8m3_eq, amp8m3, amp8m2, amp9m3]
  ring
theorem c9m3 : coef 9 3 = (1/665280) := by norm_num [ratio (show 2 < 9 by decide), c9m2, μ]

def amp9m4 (x : ℝ) : ℝ := (135135/8)*x^1 + (-675675/4)*x^3 + (2297295/8)*x^5
theorem amp9m4_eq (x : ℝ) : D 9 4 x = amp9m4 x := by
  rw [raise (show 3 ≤ 8 by decide), amp8m3_eq, amp8m4_eq, amp8m4, amp8m3, amp9m4]
  ring
theorem c9m4 : coef 9 4 = (1/51891840) := by norm_num [ratio (show 3 < 9 by decide), c9m3, μ]

def amp9m5 (x : ℝ) : ℝ := (135135/8)*x^0 + (-2027025/4)*x^2 + (11486475/8)*x^4
theorem amp9m5_eq (x : ℝ) : D 9 5 x = amp9m5 x := by
  rw [raise (show 4 ≤ 8 by decide), amp8m4_eq, amp8m5_eq, amp8m5, amp8m4, amp9m5]
  ring
theorem c9m5 : coef 9 5 = (1/3632428800) := by norm_num [ratio (show 4 < 9 by decide), c9m4, μ]

def amp9m6 (x : ℝ) : ℝ := (-2027025/2)*x^1 + (11486475/2)*x^3
theorem amp9m6_eq (x : ℝ) : D 9 6 x = amp9m6 x := by
  rw [raise (show 5 ≤ 8 by decide), amp8m5_eq, amp8m6_eq, amp8m6, amp8m5, amp9m6]
  ring
theorem c9m6 : coef 9 6 = (1/217945728000) := by norm_num [ratio (show 5 < 9 by decide), c9m5, μ]

def amp9m7 (x : ℝ) : ℝ := (-2027025/2)*x^0 + (34459425/2)*x^2
theorem amp9m7_eq (x : ℝ) : D 9 7 x = amp9m7 x := by
  rw [raise (show 6 ≤ 8 by decide), amp8m6_eq, amp8m7_eq, amp8m7, amp8m6, amp9m7]
  ring
theorem c9m7 : coef 9 7 = (1/10461394944000) := by norm_num [ratio (show 6 < 9 by decide), c9m6, μ]

def amp9m8 (x : ℝ) : ℝ := 34459425*x^1
theorem amp9m8_eq (x : ℝ) : D 9 8 x = amp9m8 x := by
  rw [raise (show 7 ≤ 8 by decide), amp8m7_eq, amp8m8_eq, amp8m8, amp8m7, amp9m8]
  ring
theorem c9m8 : coef 9 8 = (1/355687428096000) := by norm_num [ratio (show 7 < 9 by decide), c9m7, μ]

def amp9m9 (x : ℝ) : ℝ := 34459425*x^0
theorem amp9m9_eq (x : ℝ) : D 9 9 x = amp9m9 x := by
  rw [raise (show 8 ≤ 8 by decide), amp8m8_eq, D_hi (show 8 < 9 by decide), amp8m8, amp9m9]
  ring
theorem c9m9 : coef 9 9 = (1/6402373705728000) := by norm_num [ratio (show 8 < 9 by decide), c9m8, μ]

def amp10m0 (x : ℝ) : ℝ := (-63/256)*x^0 + (3465/256)*x^2 + (-15015/128)*x^4 + (45045/128)*x^6 + (-109395/256)*x^8 + (46189/256)*x^10
theorem amp10m0_eq (x : ℝ) : D 10 0 x = amp10m0 x := by
  simpa [amp10m0, Rank.Zonal.P] using (leg10 x)
theorem c10m0 : coef 10 0 = 1 := by simp [coef]

def amp10m1 (x : ℝ) : ℝ := (3465/128)*x^1 + (-15015/32)*x^3 + (135135/64)*x^5 + (-109395/32)*x^7 + (230945/128)*x^9
theorem amp10m1_eq (x : ℝ) : D 10 1 x = amp10m1 x := by
  rw [raise (show 0 ≤ 9 by decide), amp9m0_eq, amp9m1_eq, amp9m1, amp9m0, amp10m1]
  ring
theorem c10m1 : coef 10 1 = (1/110) := by norm_num [ratio (show 0 < 10 by decide), c10m0, μ]

def amp10m2 (x : ℝ) : ℝ := (3465/128)*x^0 + (-45045/32)*x^2 + (675675/64)*x^4 + (-765765/32)*x^6 + (2078505/128)*x^8
theorem amp10m2_eq (x : ℝ) : D 10 2 x = amp10m2 x := by
  rw [raise (show 1 ≤ 9 by decide), amp9m1_eq, amp9m2_eq, amp9m2, amp9m1, amp10m2]
  ring
theorem c10m2 : coef 10 2 = (1/11880) := by norm_num [ratio (show 1 < 10 by decide), c10m1, μ]

def amp10m3 (x : ℝ) : ℝ := (-45045/16)*x^1 + (675675/16)*x^3 + (-2297295/16)*x^5 + (2078505/16)*x^7
theorem amp10m3_eq (x : ℝ) : D 10 3 x = amp10m3 x := by
  rw [raise (show 2 ≤ 9 by decide), amp9m2_eq, amp9m3_eq, amp9m3, amp9m2, amp10m3]
  ring
theorem c10m3 : coef 10 3 = (1/1235520) := by norm_num [ratio (show 2 < 10 by decide), c10m2, μ]

def amp10m4 (x : ℝ) : ℝ := (-45045/16)*x^0 + (2027025/16)*x^2 + (-11486475/16)*x^4 + (14549535/16)*x^6
theorem amp10m4_eq (x : ℝ) : D 10 4 x = amp10m4 x := by
  rw [raise (show 3 ≤ 9 by decide), amp9m3_eq, amp9m4_eq, amp9m4, amp9m3, amp10m4]
  ring
theorem c10m4 : coef 10 4 = (1/121080960) := by norm_num [ratio (show 3 < 10 by decide), c10m3, μ]

def amp10m5 (x : ℝ) : ℝ := (2027025/8)*x^1 + (-11486475/4)*x^3 + (43648605/8)*x^5
theorem amp10m5_eq (x : ℝ) : D 10 5 x = amp10m5 x := by
  rw [raise (show 4 ≤ 9 by decide), amp9m4_eq, amp9m5_eq, amp9m5, amp9m4, amp10m5]
  ring
theorem c10m5 : coef 10 5 = (1/10897286400) := by norm_num [ratio (show 4 < 10 by decide), c10m4, μ]

def amp10m6 (x : ℝ) : ℝ := (2027025/8)*x^0 + (-34459425/4)*x^2 + (218243025/8)*x^4
theorem amp10m6_eq (x : ℝ) : D 10 6 x = amp10m6 x := by
  rw [raise (show 5 ≤ 9 by decide), amp9m5_eq, amp9m6_eq, amp9m6, amp9m5, amp10m6]
  ring
theorem c10m6 : coef 10 6 = (1/871782912000) := by norm_num [ratio (show 5 < 10 by decide), c10m5, μ]

def amp10m7 (x : ℝ) : ℝ := (-34459425/2)*x^1 + (218243025/2)*x^3
theorem amp10m7_eq (x : ℝ) : D 10 7 x = amp10m7 x := by
  rw [raise (show 6 ≤ 9 by decide), amp9m6_eq, amp9m7_eq, amp9m7, amp9m6, amp10m7]
  ring
theorem c10m7 : coef 10 7 = (1/59281238016000) := by norm_num [ratio (show 6 < 10 by decide), c10m6, μ]

def amp10m8 (x : ℝ) : ℝ := (-34459425/2)*x^0 + (654729075/2)*x^2
theorem amp10m8_eq (x : ℝ) : D 10 8 x = amp10m8 x := by
  rw [raise (show 7 ≤ 9 by decide), amp9m7_eq, amp9m8_eq, amp9m8, amp9m7, amp10m8]
  ring
theorem c10m8 : coef 10 8 = (1/3201186852864000) := by norm_num [ratio (show 7 < 10 by decide), c10m7, μ]

def amp10m9 (x : ℝ) : ℝ := 654729075*x^1
theorem amp10m9_eq (x : ℝ) : D 10 9 x = amp10m9 x := by
  rw [raise (show 8 ≤ 9 by decide), amp9m8_eq, amp9m9_eq, amp9m9, amp9m8, amp10m9]
  ring
theorem c10m9 : coef 10 9 = (1/121645100408832000) := by norm_num [ratio (show 8 < 10 by decide), c10m8, μ]

def amp10m10 (x : ℝ) : ℝ := 654729075*x^0
theorem amp10m10_eq (x : ℝ) : D 10 10 x = amp10m10 x := by
  rw [raise (show 9 ≤ 9 by decide), amp9m9_eq, D_hi (show 9 < 10 by decide), amp9m9, amp10m10]
  ring
theorem c10m10 : coef 10 10 = (1/2432902008176640000) := by norm_num [ratio (show 9 < 10 by decide), c10m9, μ]

def amp11m0 (x : ℝ) : ℝ := (-693/256)*x^1 + (15015/256)*x^3 + (-45045/128)*x^5 + (109395/128)*x^7 + (-230945/256)*x^9 + (88179/256)*x^11
theorem amp11m0_eq (x : ℝ) : D 11 0 x = amp11m0 x := by
  simpa [amp11m0, Rank.Zonal.P] using (leg11 x)
theorem c11m0 : coef 11 0 = 1 := by simp [coef]

def amp11m1 (x : ℝ) : ℝ := (-693/256)*x^0 + (45045/256)*x^2 + (-225225/128)*x^4 + (765765/128)*x^6 + (-2078505/256)*x^8 + (969969/256)*x^10
theorem amp11m1_eq (x : ℝ) : D 11 1 x = amp11m1 x := by
  rw [raise (show 0 ≤ 10 by decide), amp10m0_eq, amp10m1_eq, amp10m1, amp10m0, amp11m1]
  ring
theorem c11m1 : coef 11 1 = (1/132) := by norm_num [ratio (show 0 < 11 by decide), c11m0, μ]

def amp11m2 (x : ℝ) : ℝ := (45045/128)*x^1 + (-225225/32)*x^3 + (2297295/64)*x^5 + (-2078505/32)*x^7 + (4849845/128)*x^9
theorem amp11m2_eq (x : ℝ) : D 11 2 x = amp11m2 x := by
  rw [raise (show 1 ≤ 10 by decide), amp10m1_eq, amp10m2_eq, amp10m2, amp10m1, amp11m2]
  ring
theorem c11m2 : coef 11 2 = (1/17160) := by norm_num [ratio (show 1 < 11 by decide), c11m1, μ]

def amp11m3 (x : ℝ) : ℝ := (45045/128)*x^0 + (-675675/32)*x^2 + (11486475/64)*x^4 + (-14549535/32)*x^6 + (43648605/128)*x^8
theorem amp11m3_eq (x : ℝ) : D 11 3 x = amp11m3 x := by
  rw [raise (show 2 ≤ 10 by decide), amp10m2_eq, amp10m3_eq, amp10m3, amp10m2, amp11m3]
  ring
theorem c11m3 : coef 11 3 = (1/2162160) := by norm_num [ratio (show 2 < 11 by decide), c11m2, μ]

def amp11m4 (x : ℝ) : ℝ := (-675675/16)*x^1 + (11486475/16)*x^3 + (-43648605/16)*x^5 + (43648605/16)*x^7
theorem amp11m4_eq (x : ℝ) : D 11 4 x = amp11m4 x := by
  rw [raise (show 3 ≤ 10 by decide), amp10m3_eq, amp10m4_eq, amp10m4, amp10m3, amp11m4]
  ring
theorem c11m4 : coef 11 4 = (1/259459200) := by norm_num [ratio (show 3 < 11 by decide), c11m3, μ]

def amp11m5 (x : ℝ) : ℝ := (-675675/16)*x^0 + (34459425/16)*x^2 + (-218243025/16)*x^4 + (305540235/16)*x^6
theorem amp11m5_eq (x : ℝ) : D 11 5 x = amp11m5 x := by
  rw [raise (show 4 ≤ 10 by decide), amp10m4_eq, amp10m5_eq, amp10m5, amp10m4, amp11m5]
  ring
theorem c11m5 : coef 11 5 = (1/29059430400) := by norm_num [ratio (show 4 < 11 by decide), c11m4, μ]

def amp11m6 (x : ℝ) : ℝ := (34459425/8)*x^1 + (-218243025/4)*x^3 + (916620705/8)*x^5
theorem amp11m6_eq (x : ℝ) : D 11 6 x = amp11m6 x := by
  rw [raise (show 5 ≤ 10 by decide), amp10m5_eq, amp10m6_eq, amp10m6, amp10m5, amp11m6]
  ring
theorem c11m6 : coef 11 6 = (1/2964061900800) := by norm_num [ratio (show 5 < 11 by decide), c11m5, μ]

def amp11m7 (x : ℝ) : ℝ := (34459425/8)*x^0 + (-654729075/4)*x^2 + (4583103525/8)*x^4
theorem amp11m7_eq (x : ℝ) : D 11 7 x = amp11m7 x := by
  rw [raise (show 6 ≤ 10 by decide), amp10m6_eq, amp10m7_eq, amp10m7, amp10m6, amp11m7]
  ring
theorem c11m7 : coef 11 7 = (1/266765571072000) := by norm_num [ratio (show 6 < 11 by decide), c11m6, μ]

def amp11m8 (x : ℝ) : ℝ := (-654729075/2)*x^1 + (4583103525/2)*x^3
theorem amp11m8_eq (x : ℝ) : D 11 8 x = amp11m8 x := by
  rw [raise (show 7 ≤ 10 by decide), amp10m7_eq, amp10m8_eq, amp10m8, amp10m7, amp11m8]
  ring
theorem c11m8 : coef 11 8 = (1/20274183401472000) := by norm_num [ratio (show 7 < 11 by decide), c11m7, μ]

def amp11m9 (x : ℝ) : ℝ := (-654729075/2)*x^0 + (13749310575/2)*x^2
theorem amp11m9_eq (x : ℝ) : D 11 9 x = amp11m9 x := by
  rw [raise (show 8 ≤ 10 by decide), amp10m8_eq, amp10m9_eq, amp10m9, amp10m8, amp11m9]
  ring
theorem c11m9 : coef 11 9 = (1/1216451004088320000) := by norm_num [ratio (show 8 < 11 by decide), c11m8, μ]

def amp11m10 (x : ℝ) : ℝ := 13749310575*x^1
theorem amp11m10_eq (x : ℝ) : D 11 10 x = amp11m10 x := by
  rw [raise (show 9 ≤ 10 by decide), amp10m9_eq, amp10m10_eq, amp10m10, amp10m9, amp11m10]
  ring
theorem c11m10 : coef 11 10 = (1/51090942171709440000) := by norm_num [ratio (show 9 < 11 by decide), c11m9, μ]

def amp11m11 (x : ℝ) : ℝ := 13749310575*x^0
theorem amp11m11_eq (x : ℝ) : D 11 11 x = amp11m11 x := by
  rw [raise (show 10 ≤ 10 by decide), amp10m10_eq, D_hi (show 10 < 11 by decide), amp10m10, amp11m11]
  ring
theorem c11m11 : coef 11 11 = (1/1124000727777607680000) := by norm_num [ratio (show 10 < 11 by decide), c11m10, μ]

def amp12m0 (x : ℝ) : ℝ := (231/1024)*x^0 + (-9009/512)*x^2 + (225225/1024)*x^4 + (-255255/256)*x^6 + (2078505/1024)*x^8 + (-969969/512)*x^10 + (676039/1024)*x^12
theorem amp12m0_eq (x : ℝ) : D 12 0 x = amp12m0 x := by
  simpa [amp12m0, Rank.Zonal.P] using (leg12 x)
theorem c12m0 : coef 12 0 = 1 := by simp [coef]

def amp12m1 (x : ℝ) : ℝ := (-9009/256)*x^1 + (225225/256)*x^3 + (-765765/128)*x^5 + (2078505/128)*x^7 + (-4849845/256)*x^9 + (2028117/256)*x^11
theorem amp12m1_eq (x : ℝ) : D 12 1 x = amp12m1 x := by
  rw [raise (show 0 ≤ 11 by decide), amp11m0_eq, amp11m1_eq, amp11m1, amp11m0, amp12m1]
  ring
theorem c12m1 : coef 12 1 = (1/156) := by norm_num [ratio (show 0 < 12 by decide), c12m0, μ]

def amp12m2 (x : ℝ) : ℝ := (-9009/256)*x^0 + (675675/256)*x^2 + (-3828825/128)*x^4 + (14549535/128)*x^6 + (-43648605/256)*x^8 + (22309287/256)*x^10
theorem amp12m2_eq (x : ℝ) : D 12 2 x = amp12m2 x := by
  rw [raise (show 1 ≤ 11 by decide), amp11m1_eq, amp11m2_eq, amp11m2, amp11m1, amp12m2]
  ring
theorem c12m2 : coef 12 2 = (1/24024) := by norm_num [ratio (show 1 < 12 by decide), c12m1, μ]

def amp12m3 (x : ℝ) : ℝ := (675675/128)*x^1 + (-3828825/32)*x^3 + (43648605/64)*x^5 + (-43648605/32)*x^7 + (111546435/128)*x^9
theorem amp12m3_eq (x : ℝ) : D 12 3 x = amp12m3 x := by
  rw [raise (show 2 ≤ 11 by decide), amp11m2_eq, amp11m3_eq, amp11m3, amp11m2, amp12m3]
  ring
theorem c12m3 : coef 12 3 = (1/3603600) := by norm_num [ratio (show 2 < 12 by decide), c12m2, μ]

def amp12m4 (x : ℝ) : ℝ := (675675/128)*x^0 + (-11486475/32)*x^2 + (218243025/64)*x^4 + (-305540235/32)*x^6 + (1003917915/128)*x^8
theorem amp12m4_eq (x : ℝ) : D 12 4 x = amp12m4 x := by
  rw [raise (show 3 ≤ 11 by decide), amp11m3_eq, amp11m4_eq, amp11m4, amp11m3, amp12m4]
  ring
theorem c12m4 : coef 12 4 = (1/518918400) := by norm_num [ratio (show 3 < 12 by decide), c12m3, μ]

def amp12m5 (x : ℝ) : ℝ := (-11486475/16)*x^1 + (218243025/16)*x^3 + (-916620705/16)*x^5 + (1003917915/16)*x^7
theorem amp12m5_eq (x : ℝ) : D 12 5 x = amp12m5 x := by
  rw [raise (show 4 ≤ 11 by decide), amp11m4_eq, amp11m5_eq, amp11m5, amp11m4, amp12m5]
  ring
theorem c12m5 : coef 12 5 = (1/70572902400) := by norm_num [ratio (show 4 < 12 by decide), c12m4, μ]

def amp12m6 (x : ℝ) : ℝ := (-11486475/16)*x^0 + (654729075/16)*x^2 + (-4583103525/16)*x^4 + (7027425405/16)*x^6
theorem amp12m6_eq (x : ℝ) : D 12 6 x = amp12m6 x := by
  rw [raise (show 5 ≤ 11 by decide), amp11m5_eq, amp11m6_eq, amp11m6, amp11m5, amp12m6]
  ring
theorem c12m6 : coef 12 6 = (1/8892185702400) := by norm_num [ratio (show 5 < 12 by decide), c12m5, μ]

def amp12m7 (x : ℝ) : ℝ := (654729075/8)*x^1 + (-4583103525/4)*x^3 + (21082276215/8)*x^5
theorem amp12m7_eq (x : ℝ) : D 12 7 x = amp12m7 x := by
  rw [raise (show 6 ≤ 11 by decide), amp11m6_eq, amp11m7_eq, amp11m7, amp11m6, amp12m7]
  ring
theorem c12m7 : coef 12 7 = (1/1013709170073600) := by norm_num [ratio (show 6 < 12 by decide), c12m6, μ]

def amp12m8 (x : ℝ) : ℝ := (654729075/8)*x^0 + (-13749310575/4)*x^2 + (105411381075/8)*x^4
theorem amp12m8_eq (x : ℝ) : D 12 8 x = amp12m8 x := by
  rw [raise (show 7 ≤ 11 by decide), amp11m7_eq, amp11m8_eq, amp11m8, amp11m7, amp12m8]
  ring
theorem c12m8 : coef 12 8 = (1/101370917007360000) := by norm_num [ratio (show 7 < 12 by decide), c12m7, μ]

def amp12m9 (x : ℝ) : ℝ := (-13749310575/2)*x^1 + (105411381075/2)*x^3
theorem amp12m9_eq (x : ℝ) : D 12 9 x = amp12m9 x := by
  rw [raise (show 8 ≤ 11 by decide), amp11m8_eq, amp11m9_eq, amp11m9, amp11m8, amp12m9]
  ring
theorem c12m9 : coef 12 9 = (1/8515157028618240000) := by norm_num [ratio (show 8 < 12 by decide), c12m8, μ]

def amp12m10 (x : ℝ) : ℝ := (-13749310575/2)*x^0 + (316234143225/2)*x^2
theorem amp12m10_eq (x : ℝ) : D 12 10 x = amp12m10 x := by
  rw [raise (show 9 ≤ 11 by decide), amp11m9_eq, amp11m10_eq, amp11m10, amp11m9, amp12m10]
  ring
theorem c12m10 : coef 12 10 = (1/562000363888803840000) := by norm_num [ratio (show 9 < 12 by decide), c12m9, μ]

def amp12m11 (x : ℝ) : ℝ := 316234143225*x^1
theorem amp12m11_eq (x : ℝ) : D 12 11 x = amp12m11 x := by
  rw [raise (show 10 ≤ 11 by decide), amp11m10_eq, amp11m11_eq, amp11m11, amp11m10, amp12m11]
  ring
theorem c12m11 : coef 12 11 = (1/25852016738884976640000) := by norm_num [ratio (show 10 < 12 by decide), c12m10, μ]

def amp12m12 (x : ℝ) : ℝ := 316234143225*x^0
theorem amp12m12_eq (x : ℝ) : D 12 12 x = amp12m12 x := by
  rw [raise (show 11 ≤ 11 by decide), amp11m11_eq, D_hi (show 11 < 12 by decide), amp11m11, amp12m12]
  ring
theorem c12m12 : coef 12 12 = (1/620448401733239439360000) := by norm_num [ratio (show 11 < 12 by decide), c12m11, μ]

def amp13m0 (x : ℝ) : ℝ := (3003/1024)*x^1 + (-45045/512)*x^3 + (765765/1024)*x^5 + (-692835/256)*x^7 + (4849845/1024)*x^9 + (-2028117/512)*x^11 + (1300075/1024)*x^13
theorem amp13m0_eq (x : ℝ) : D 13 0 x = amp13m0 x := by
  simpa [amp13m0, Rank.Zonal.P] using (leg13 x)
theorem c13m0 : coef 13 0 = 1 := by simp [coef]

def amp13m1 (x : ℝ) : ℝ := (3003/1024)*x^0 + (-135135/512)*x^2 + (3828825/1024)*x^4 + (-4849845/256)*x^6 + (43648605/1024)*x^8 + (-22309287/512)*x^10 + (16900975/1024)*x^12
theorem amp13m1_eq (x : ℝ) : D 13 1 x = amp13m1 x := by
  rw [raise (show 0 ≤ 12 by decide), amp12m0_eq, amp12m1_eq, amp12m1, amp12m0, amp13m1]
  ring
theorem c13m1 : coef 13 1 = (1/182) := by norm_num [ratio (show 0 < 13 by decide), c13m0, μ]

def amp13m2 (x : ℝ) : ℝ := (-135135/256)*x^1 + (3828825/256)*x^3 + (-14549535/128)*x^5 + (43648605/128)*x^7 + (-111546435/256)*x^9 + (50702925/256)*x^11
theorem amp13m2_eq (x : ℝ) : D 13 2 x = amp13m2 x := by
  rw [raise (show 1 ≤ 12 by decide), amp12m1_eq, amp12m2_eq, amp12m2, amp12m1, amp13m2]
  ring
theorem c13m2 : coef 13 2 = (1/32760) := by norm_num [ratio (show 1 < 13 by decide), c13m1, μ]

def amp13m3 (x : ℝ) : ℝ := (-135135/256)*x^0 + (11486475/256)*x^2 + (-72747675/128)*x^4 + (305540235/128)*x^6 + (-1003917915/256)*x^8 + (557732175/256)*x^10
theorem amp13m3_eq (x : ℝ) : D 13 3 x = amp13m3 x := by
  rw [raise (show 2 ≤ 12 by decide), amp12m2_eq, amp12m3_eq, amp12m3, amp12m2, amp13m3]
  ring
theorem c13m3 : coef 13 3 = (1/5765760) := by norm_num [ratio (show 2 < 13 by decide), c13m2, μ]

def amp13m4 (x : ℝ) : ℝ := (11486475/128)*x^1 + (-72747675/32)*x^3 + (916620705/64)*x^5 + (-1003917915/32)*x^7 + (2788660875/128)*x^9
theorem amp13m4_eq (x : ℝ) : D 13 4 x = amp13m4 x := by
  rw [raise (show 3 ≤ 12 by decide), amp12m3_eq, amp12m4_eq, amp12m4, amp12m3, amp13m4]
  ring
theorem c13m4 : coef 13 4 = (1/980179200) := by norm_num [ratio (show 3 < 13 by decide), c13m3, μ]

def amp13m5 (x : ℝ) : ℝ := (11486475/128)*x^0 + (-218243025/32)*x^2 + (4583103525/64)*x^4 + (-7027425405/32)*x^6 + (25097947875/128)*x^8
theorem amp13m5_eq (x : ℝ) : D 13 5 x = amp13m5 x := by
  rw [raise (show 4 ≤ 12 by decide), amp12m4_eq, amp12m5_eq, amp12m5, amp12m4, amp13m5]
  ring
theorem c13m5 : coef 13 5 = (1/158789030400) := by norm_num [ratio (show 4 < 13 by decide), c13m4, μ]

def amp13m6 (x : ℝ) : ℝ := (-218243025/16)*x^1 + (4583103525/16)*x^3 + (-21082276215/16)*x^5 + (25097947875/16)*x^7
theorem amp13m6_eq (x : ℝ) : D 13 6 x = amp13m6 x := by
  rw [raise (show 5 ≤ 12 by decide), amp12m5_eq, amp12m6_eq, amp12m6, amp12m5, amp13m6]
  ring
theorem c13m6 : coef 13 6 = (1/24135932620800) := by norm_num [ratio (show 5 < 13 by decide), c13m5, μ]

def amp13m7 (x : ℝ) : ℝ := (-218243025/16)*x^0 + (13749310575/16)*x^2 + (-105411381075/16)*x^4 + (175685635125/16)*x^6
theorem amp13m7_eq (x : ℝ) : D 13 7 x = amp13m7 x := by
  rw [raise (show 6 ≤ 12 by decide), amp12m6_eq, amp12m7_eq, amp12m7, amp12m6, amp13m7]
  ring
theorem c13m7 : coef 13 7 = (1/3379030566912000) := by norm_num [ratio (show 6 < 13 by decide), c13m6, μ]

def amp13m8 (x : ℝ) : ℝ := (13749310575/8)*x^1 + (-105411381075/4)*x^3 + (527056905375/8)*x^5
theorem amp13m8_eq (x : ℝ) : D 13 8 x = amp13m8 x := by
  rw [raise (show 7 ≤ 12 by decide), amp12m7_eq, amp12m8_eq, amp12m8, amp12m7, amp13m8]
  ring
theorem c13m8 : coef 13 8 = (1/425757851430912000) := by norm_num [ratio (show 7 < 13 by decide), c13m7, μ]

def amp13m9 (x : ℝ) : ℝ := (13749310575/8)*x^0 + (-316234143225/4)*x^2 + (2635284526875/8)*x^4
theorem amp13m9_eq (x : ℝ) : D 13 9 x = amp13m9 x := by
  rw [raise (show 8 ≤ 12 by decide), amp12m8_eq, amp12m9_eq, amp12m9, amp12m8, amp13m9]
  ring
theorem c13m9 : coef 13 9 = (1/46833363657400320000) := by norm_num [ratio (show 8 < 13 by decide), c13m8, μ]

def amp13m10 (x : ℝ) : ℝ := (-316234143225/2)*x^1 + (2635284526875/2)*x^3
theorem amp13m10_eq (x : ℝ) : D 13 10 x = amp13m10 x := by
  rw [raise (show 9 ≤ 12 by decide), amp12m9_eq, amp12m10_eq, amp12m10, amp12m9, amp13m10]
  ring
theorem c13m10 : coef 13 10 = (1/4308669456480829440000) := by norm_num [ratio (show 9 < 13 by decide), c13m9, μ]

def amp13m11 (x : ℝ) : ℝ := (-316234143225/2)*x^0 + (7905853580625/2)*x^2
theorem amp13m11_eq (x : ℝ) : D 13 11 x = amp13m11 x := by
  rw [raise (show 10 ≤ 12 by decide), amp12m10_eq, amp12m11_eq, amp12m11, amp12m10, amp13m11]
  ring
theorem c13m11 : coef 13 11 = (1/310224200866619719680000) := by norm_num [ratio (show 10 < 13 by decide), c13m10, μ]

def amp13m12 (x : ℝ) : ℝ := 7905853580625*x^1
theorem amp13m12_eq (x : ℝ) : D 13 12 x = amp13m12 x := by
  rw [raise (show 11 ≤ 12 by decide), amp12m11_eq, amp12m12_eq, amp12m12, amp12m11, amp13m12]
  ring
theorem c13m12 : coef 13 12 = (1/15511210043330985984000000) := by norm_num [ratio (show 11 < 13 by decide), c13m11, μ]

def amp13m13 (x : ℝ) : ℝ := 7905853580625*x^0
theorem amp13m13_eq (x : ℝ) : D 13 13 x = amp13m13 x := by
  rw [raise (show 12 ≤ 12 by decide), amp12m12_eq, D_hi (show 12 < 13 by decide), amp12m12, amp13m13]
  ring
theorem c13m13 : coef 13 13 = (1/403291461126605635584000000) := by norm_num [ratio (show 12 < 13 by decide), c13m12, μ]

def amp14m0 (x : ℝ) : ℝ := (-429/2048)*x^0 + (45045/2048)*x^2 + (-765765/2048)*x^4 + (4849845/2048)*x^6 + (-14549535/2048)*x^8 + (22309287/2048)*x^10 + (-16900975/2048)*x^12 + (5014575/2048)*x^14
theorem amp14m0_eq (x : ℝ) : D 14 0 x = amp14m0 x := by
  simpa [amp14m0, Rank.Zonal.P] using (leg14 x)
theorem c14m0 : coef 14 0 = 1 := by simp [coef]

def amp14m1 (x : ℝ) : ℝ := (45045/1024)*x^1 + (-765765/512)*x^3 + (14549535/1024)*x^5 + (-14549535/256)*x^7 + (111546435/1024)*x^9 + (-50702925/512)*x^11 + (35102025/1024)*x^13
theorem amp14m1_eq (x : ℝ) : D 14 1 x = amp14m1 x := by
  rw [raise (show 0 ≤ 13 by decide), amp13m0_eq, amp13m1_eq, amp13m1, amp13m0, amp14m1]
  ring
theorem c14m1 : coef 14 1 = (1/210) := by norm_num [ratio (show 0 < 14 by decide), c14m0, μ]

def amp14m2 (x : ℝ) : ℝ := (45045/1024)*x^0 + (-2297295/512)*x^2 + (72747675/1024)*x^4 + (-101846745/256)*x^6 + (1003917915/1024)*x^8 + (-557732175/512)*x^10 + (456326325/1024)*x^12
theorem amp14m2_eq (x : ℝ) : D 14 2 x = amp14m2 x := by
  rw [raise (show 1 ≤ 13 by decide), amp13m1_eq, amp13m2_eq, amp13m2, amp13m1, amp14m2]
  ring
theorem c14m2 : coef 14 2 = (1/43680) := by norm_num [ratio (show 1 < 14 by decide), c14m1, μ]

def amp14m3 (x : ℝ) : ℝ := (-2297295/256)*x^1 + (72747675/256)*x^3 + (-305540235/128)*x^5 + (1003917915/128)*x^7 + (-2788660875/256)*x^9 + (1368978975/256)*x^11
theorem amp14m3_eq (x : ℝ) : D 14 3 x = amp14m3 x := by
  rw [raise (show 2 ≤ 13 by decide), amp13m2_eq, amp13m3_eq, amp13m3, amp13m2, amp14m3]
  ring
theorem c14m3 : coef 14 3 = (1/8910720) := by norm_num [ratio (show 2 < 14 by decide), c14m2, μ]

def amp14m4 (x : ℝ) : ℝ := (-2297295/256)*x^0 + (218243025/256)*x^2 + (-1527701175/128)*x^4 + (7027425405/128)*x^6 + (-25097947875/256)*x^8 + (15058768725/256)*x^10
theorem amp14m4_eq (x : ℝ) : D 14 4 x = amp14m4 x := by
  rw [raise (show 3 ≤ 13 by decide), amp13m3_eq, amp13m4_eq, amp13m4, amp13m3, amp14m4]
  ring
theorem c14m4 : coef 14 4 = (1/1764322560) := by norm_num [ratio (show 3 < 14 by decide), c14m3, μ]

def amp14m5 (x : ℝ) : ℝ := (218243025/128)*x^1 + (-1527701175/32)*x^3 + (21082276215/64)*x^5 + (-25097947875/32)*x^7 + (75293843625/128)*x^9
theorem amp14m5_eq (x : ℝ) : D 14 5 x = amp14m5 x := by
  rw [raise (show 4 ≤ 13 by decide), amp13m4_eq, amp13m5_eq, amp13m5, amp13m4, amp14m5]
  ring
theorem c14m5 : coef 14 5 = (1/335221286400) := by norm_num [ratio (show 4 < 14 by decide), c14m4, μ]

def amp14m6 (x : ℝ) : ℝ := (218243025/128)*x^0 + (-4583103525/32)*x^2 + (105411381075/64)*x^4 + (-175685635125/32)*x^6 + (677644592625/128)*x^8
theorem amp14m6_eq (x : ℝ) : D 14 6 x = amp14m6 x := by
  rw [raise (show 5 ≤ 13 by decide), amp13m5_eq, amp13m6_eq, amp13m6, amp13m5, amp14m6]
  ring
theorem c14m6 : coef 14 6 = (1/60339831552000) := by norm_num [ratio (show 5 < 14 by decide), c14m5, μ]

def amp14m7 (x : ℝ) : ℝ := (-4583103525/16)*x^1 + (105411381075/16)*x^3 + (-527056905375/16)*x^5 + (677644592625/16)*x^7
theorem amp14m7_eq (x : ℝ) : D 14 7 x = amp14m7 x := by
  rw [raise (show 6 ≤ 13 by decide), amp13m6_eq, amp13m7_eq, amp13m7, amp13m6, amp14m7]
  ring
theorem c14m7 : coef 14 7 = (1/10137091700736000) := by norm_num [ratio (show 6 < 14 by decide), c14m6, μ]

def amp14m8 (x : ℝ) : ℝ := (-4583103525/16)*x^0 + (316234143225/16)*x^2 + (-2635284526875/16)*x^4 + (4743512148375/16)*x^6
theorem amp14m8_eq (x : ℝ) : D 14 8 x = amp14m8 x := by
  rw [raise (show 7 ≤ 13 by decide), amp13m7_eq, amp13m8_eq, amp13m8, amp13m7, amp14m8]
  ring
theorem c14m8 : coef 14 8 = (1/1561112121913344000) := by norm_num [ratio (show 7 < 14 by decide), c14m7, μ]

def amp14m9 (x : ℝ) : ℝ := (316234143225/8)*x^1 + (-2635284526875/4)*x^3 + (14230536445125/8)*x^5
theorem amp14m9_eq (x : ℝ) : D 14 9 x = amp14m9 x := by
  rw [raise (show 8 ≤ 13 by decide), amp13m8_eq, amp13m9_eq, amp13m9, amp13m8, amp14m9]
  ring
theorem c14m9 : coef 14 9 = (1/215433472824041472000) := by norm_num [ratio (show 8 < 14 by decide), c14m8, μ]

def amp14m10 (x : ℝ) : ℝ := (316234143225/8)*x^0 + (-7905853580625/4)*x^2 + (71152682225625/8)*x^4
theorem amp14m10_eq (x : ℝ) : D 14 10 x = amp14m10 x := by
  rw [raise (show 9 ≤ 13 by decide), amp13m9_eq, amp13m10_eq, amp13m10, amp13m9, amp14m10]
  ring
theorem c14m10 : coef 14 10 = (1/25852016738884976640000) := by norm_num [ratio (show 9 < 14 by decide), c14m9, μ]

def amp14m11 (x : ℝ) : ℝ := (-7905853580625/2)*x^1 + (71152682225625/2)*x^3
theorem amp14m11_eq (x : ℝ) : D 14 11 x = amp14m11 x := by
  rw [raise (show 10 ≤ 13 by decide), amp13m10_eq, amp13m11_eq, amp13m11, amp13m10, amp14m11]
  ring
theorem c14m11 : coef 14 11 = (1/2585201673888497664000000) := by norm_num [ratio (show 10 < 14 by decide), c14m10, μ]

def amp14m12 (x : ℝ) : ℝ := (-7905853580625/2)*x^0 + (213458046676875/2)*x^2
theorem amp14m12_eq (x : ℝ) : D 14 12 x = amp14m12 x := by
  rw [raise (show 11 ≤ 13 by decide), amp13m11_eq, amp13m12_eq, amp13m12, amp13m11, amp14m12]
  ring
theorem c14m12 : coef 14 12 = (1/201645730563302817792000000) := by norm_num [ratio (show 11 < 14 by decide), c14m11, μ]

def amp14m13 (x : ℝ) : ℝ := 213458046676875*x^1
theorem amp14m13_eq (x : ℝ) : D 14 13 x = amp14m13 x := by
  rw [raise (show 12 ≤ 13 by decide), amp13m12_eq, amp13m13_eq, amp13m13, amp13m12, amp14m13]
  ring
theorem c14m13 : coef 14 13 = (1/10888869450418352160768000000) := by norm_num [ratio (show 12 < 14 by decide), c14m12, μ]

def amp14m14 (x : ℝ) : ℝ := 213458046676875*x^0
theorem amp14m14_eq (x : ℝ) : D 14 14 x = amp14m14 x := by
  rw [raise (show 13 ≤ 13 by decide), amp13m13_eq, D_hi (show 13 < 14 by decide), amp13m13, amp14m14]
  ring
theorem c14m14 : coef 14 14 = (1/304888344611713860501504000000) := by norm_num [ratio (show 13 < 14 by decide), c14m13, μ]

end T22.Force
