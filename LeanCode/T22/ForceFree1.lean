import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free1 (x : ℝ) := (8828325430657 / 10000000000000) + (164362928919 / 250000000000) * T22.Rank.Zonal.P 1 x + (2284590054263 / 5000000000000) * T22.Rank.Zonal.P 2 x + (2921217417529 / 10000000000000) * T22.Rank.Zonal.P 3 x + (1311115923 / 7812500000) * T22.Rank.Zonal.P 4 x + (25960071333 / 312500000000) * T22.Rank.Zonal.P 5 x + (325055713001 / 10000000000000) * T22.Rank.Zonal.P 6 x + (15872703209 / 2000000000000) * T22.Rank.Zonal.P 7 x + (17949103489 / 10000000000000) * T22.Rank.Zonal.P 10 x + (795635721 / 312500000000) * T22.Rank.Zonal.P 11 x + (3927124061 / 2000000000000) * T22.Rank.Zonal.P 12 x + (46114403 / 50000000000) * T22.Rank.Zonal.P 13 x + (2127729067 / 10000000000000) * T22.Rank.Zonal.P 14 x

namespace free1
def par : PParams := ⟨29, 76, 76, 371, 7, 0, 0⟩
def data : ℕ := 0x7ffffda1800e577159b800000000000000000080004cfc4db172b722c80000000000000000007ffb951a06c57454c0080000000000000000008026bfff3426b8e884080000000000000000007f1e34dd3ddf9f7b100800000000000000000083978fa29d3b6847000800000000000000000075878d7f95f92e78400800000000000000000095fd83ab2c36ac5400080000000000000000005ef2397737272cc00008000000000000000000a2f4cbd6170e8c400008000000000000000000665d74344808e74000080000000000000000008dc56b7bb707a000000800000000000000000078c75bbd16c83c000008000000000000000000849ffb9deb7b100000080000000000000000007d0ec37b31c6a000000812309ce54000000000
def cut : List ℕ := [64, 96, 100, 101, 102, 104, 112, 128, 160, 168, 176, 184, 192, 208, 216, 224, 232, 240, 248, 252, 256]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 335544320000000000000 * (1 - r * (free1 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 335544320000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -868422445286769557504 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 1365039321611690311680 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -2131338707963228454912 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 4064532365315858759680 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -7566100497434095124480 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 10317259620258689581056 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -9755762969544152580096 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 6490388132285273948160 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -3090345301789778672640 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 1060181738219450429440 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -260322180735491919616 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 44675694295136503872 := by decide +kernel
  have h24 : coefZG par data 24 = 0 := by decide +kernel
  have h25 : coefZG par data 25 = -5093113316398248960 := by decide +kernel
  have h26 : coefZG par data 26 = 0 := by decide +kernel
  have h27 : coefZG par data 27 = 346712141596422700 := by decide +kernel
  have h28 : coefZG par data 28 = 0 := by decide +kernel
  have h29 : coefZG par data 29 = -10669656986151525 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 29 from rfl, sum_range_succ _ 29, sum_range_succ _ 28, sum_range_succ _ 27, sum_range_succ _ 26, sum_range_succ _ 25, sum_range_succ _ 24, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, free1, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, leg12, leg13, leg14, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free1 (1-r^2/2) + 0 ≤ r⁻¹ :=
  have lo : ((0:ℕ):ℝ) - par.off ≤ r * 2^par.s := by
    simpa [par] using (mul_pos hr (by positivity : (0:ℝ) < 2^7)).le
  have hi : r ≤ ((lastCut 0 cut : ℝ) - par.off) / 2 ^ par.s := by
    rw [show lastCut 0 cut = 256 from rfl]
    norm_num [par]
    linarith
  have he := (checkPoly_sound par data 0 cut ok r
    ((div_le_iff₀ (by positivity : (0:ℝ) < 2^par.s)).mpr lo) hi).1
  have hq := he.trans_eq (eval r)
  (mul_le_mul_iff_right₀ hr).mp (by rw [mul_inv_cancel₀ hr.ne']; linarith only [hq])
end free1

end T22.Force
