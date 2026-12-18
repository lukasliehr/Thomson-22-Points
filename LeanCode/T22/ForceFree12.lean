import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free12 (x : ℝ) := (1766588254169 / 2000000000000) + (6587402102471 / 10000000000000) * T22.Rank.Zonal.P 1 x + (2293777630569 / 5000000000000) * T22.Rank.Zonal.P 2 x + (2941247127981 / 10000000000000) * T22.Rank.Zonal.P 3 x + (848019224581 / 5000000000000) * T22.Rank.Zonal.P 4 x + (843574610573 / 10000000000000) * T22.Rank.Zonal.P 5 x + (664142477 / 20000000000) * T22.Rank.Zonal.P 6 x + (20413085621 / 2500000000000) * T22.Rank.Zonal.P 7 x + (1185952687 / 625000000000) * T22.Rank.Zonal.P 10 x + (13684090497 / 5000000000000) * T22.Rank.Zonal.P 11 x + (21592605809 / 10000000000000) * T22.Rank.Zonal.P 12 x + (10514913287 / 10000000000000) * T22.Rank.Zonal.P 13 x + (1291825947 / 5000000000000) * T22.Rank.Zonal.P 14 x

namespace free12
def par : PParams := ⟨29, 75, 75, 399, 8, 0, 0⟩
def data : ℕ := 0x1fffff47e2a6c581905c00000000000000000080005cb11400199a14d0000000000000000001ffeae8152b5c837f7c4000000000000000000802ddbacaf6e28811c10000000000000000001fbdc66d077e38fabc04000000000000000000842d8021bf13980c6010000000000000000001cfb4d12393cf4bd800400000000000000000099249c51eac9e54000100000000000000000016a14ca5030a12780004000000000000000000a74d327cbf1d0d2000100000000000000000018dedf70f9351fd000040000000000000000008f025d4cbe04b4000010000000000000000001e1be77f02ba9200000400000000000000000084b27a372e37b0000010000000000000000001f42f1ed98307000000409184e72a000000000
def cut : List ℕ := [128, 192, 200, 201, 202, 204, 208, 224, 256, 320, 352, 368, 384, 416, 432, 448, 464, 480, 496, 504, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 167772160000000000000 * (1 - r * (free12 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 167772160000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -435931077117298606080 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 693181029219123068928 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -1116248727650499035136 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 2214972302764476989440 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -4208456754489903677440 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 5799885316197571952640 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -5531027026121172516864 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 3710453403146580000768 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -1781722450594126909440 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 616525071424921035520 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -152704220038483191936 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 26435396968590346464 := by decide +kernel
  have h24 : coefZG par data 24 = 0 := by decide +kernel
  have h25 : coefZG par data 25 = -3039883196515287304 := by decide +kernel
  have h26 : coefZG par data 26 = 0 := by decide +kernel
  have h27 : coefZG par data 27 = 208723178532163750 := by decide +kernel
  have h28 : coefZG par data 28 = 0 := by decide +kernel
  have h29 : coefZG par data 29 = -6477958098177525 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 29 from rfl, sum_range_succ _ 29, sum_range_succ _ 28, sum_range_succ _ 27, sum_range_succ _ 26, sum_range_succ _ 25, sum_range_succ _ 24, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, free12, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, leg12, leg13, leg14, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free12 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end free12

end T22.Force
