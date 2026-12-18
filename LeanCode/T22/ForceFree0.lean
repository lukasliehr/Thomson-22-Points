import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free0 (x : ℝ) := (8827129391983 / 10000000000000) + (3285607736117 / 5000000000000) * T22.Rank.Zonal.P 1 x + (4564555877981 / 10000000000000) * T22.Rank.Zonal.P 2 x + (2916260672651 / 10000000000000) * T22.Rank.Zonal.P 3 x + (1673822674009 / 10000000000000) * T22.Rank.Zonal.P 4 x + (206869009381 / 2500000000000) * T22.Rank.Zonal.P 5 x + (323220149403 / 10000000000000) * T22.Rank.Zonal.P 6 x + (19684583693 / 2500000000000) * T22.Rank.Zonal.P 7 x + (17613260419 / 10000000000000) * T22.Rank.Zonal.P 10 x + (3102718643 / 1250000000000) * T22.Rank.Zonal.P 11 x + (18981950911 / 10000000000000) * T22.Rank.Zonal.P 12 x + (8819948727 / 10000000000000) * T22.Rank.Zonal.P 13 x + (1003701411 / 5000000000000) * T22.Rank.Zonal.P 14 x

namespace free0
def par : PParams := ⟨29, 75, 75, 399, 8, 0, 0⟩
def data : ℕ := 0x1fffff70f31da372d09c000000000000000000800048c4d6b290bb5cd0000000000000000001ffef43c820dc4a413840000000000000000008024c634928cc58c3c10000000000000000001fca511a288038a3ce04000000000000000000836c69d96c31f1fcc010000000000000000001d7fea2ad38f7f5b3004000000000000000000950d5b138aab3ea000100000000000000000018122ea4a3dd9c9e0004000000000000000000a19f89bc5defc48000100000000000000000019d0aebad0bcf0d000040000000000000000008d6257caa7fd82000010000000000000000001e388efdfebd38000004000000000000000000849acb176529a0000010000000000000000001f43e1f001756000000409184e72a000000000
def cut : List ℕ := [128, 192, 200, 202, 203, 204, 208, 224, 256, 320, 336, 352, 368, 384, 416, 432, 448, 464, 480, 496, 504, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 167772160000000000000 * (1 - r * (free0 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 167772160000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -433769264459315937280 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 679528087361670873088 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -1050176453250052521984 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 1975152226558211522560 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -3650881500942218690560 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 4961907848543165743104 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -4680441184779531730944 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 3106752079836589916160 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -1475936177460081891840 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 505217970467977029120 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -123785018997834745408 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 21198905878285935072 := by decide +kernel
  have h24 : coefZG par data 24 = 0 := by decide +kernel
  have h25 : coefZG par data 25 = -2411800463489596816 := by decide +kernel
  have h26 : coefZG par data 26 = 0 := by decide +kernel
  have h27 : coefZG par data 27 = 163860997768338150 := by decide +kernel
  have h28 : coefZG par data 28 = 0 := by decide +kernel
  have h29 : coefZG par data 29 = -5033136003065325 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 29 from rfl, sum_range_succ _ 29, sum_range_succ _ 28, sum_range_succ _ 27, sum_range_succ _ 26, sum_range_succ _ 25, sum_range_succ _ 24, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, free0, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, leg12, leg13, leg14, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free0 (1-r^2/2) + 0 ≤ r⁻¹ :=
  have lo : ((0:ℕ):ℝ) - par.off ≤ r * 2^par.s := by
    simpa [par] using (mul_pos hr (by positivity : (0:ℝ) < 2^8)).le
  have hi : r ≤ ((lastCut 0 cut : ℝ) - par.off) / 2 ^ par.s := by
    rw [show lastCut 0 cut = 512 from rfl]
    norm_num [par]
    linarith
  have he := (checkPoly_sound par data 0 cut ok r
    ((div_le_iff₀ (by positivity : (0:ℝ) < 2^par.s)).mpr lo) hi).1
  have hq := he.trans_eq (eval r)
  (mul_le_mul_iff_right₀ hr).mp (by rw [mul_inv_cancel₀ hr.ne']; linarith only [hq])
end free0

end T22.Force
