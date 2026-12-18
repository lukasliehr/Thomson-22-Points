import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def cap7 (x : ℝ) := (1764510913137 / 2000000000000) + (6559954921101 / 10000000000000) * T22.Rank.Zonal.P 1 x + (2275579126391 / 5000000000000) * T22.Rank.Zonal.P 2 x + (2903799393711 / 10000000000000) * T22.Rank.Zonal.P 3 x + (1662528028179 / 10000000000000) * T22.Rank.Zonal.P 4 x + (408560039087 / 5000000000000) * T22.Rank.Zonal.P 5 x + (63006704543 / 2000000000000) * T22.Rank.Zonal.P 6 x + (1870407861 / 250000000000) * T22.Rank.Zonal.P 7 x + (14301808753 / 10000000000000) * T22.Rank.Zonal.P 10 x + (17998721133 / 10000000000000) * T22.Rank.Zonal.P 11 x + (11339921867 / 10000000000000) * T22.Rank.Zonal.P 12 x + (884789029 / 2500000000000) * T22.Rank.Zonal.P 13 x + (4772527 / 2000000000000) * T22.Rank.Zonal.P 14 x

namespace cap7
def par : PParams := ⟨29, 75, 75, 399, 8, 0, 0⟩
def data : ℕ := 0x1ffffffc995a11bb6adc000000000000000000800009a94717e3062f90000000000000000001fffbf68662b7348f984000000000000000000800cd4648173274e5010000000000000000001fe78e8b635f690f4c0400000000000000000081ead624b14d89108010000000000000000001e5800884f097d4b0004000000000000000000900938d6dcf55c00001000000000000000000193260d537c0d9540004000000000000000000a01d06d975c0d600001000000000000000000195b9f431ed9f6c00004000000000000000000914eb36e7d45e8000010000000000000000001d029a340f57fe00000400000000000000000088ea1a65e6d040000010000000000000000001e893a3eea825000000412309ce54000000000
def cut : List ℕ := [128, 192, 200, 202, 203, 204, 208, 224, 256, 320, 328, 336, 352, 368, 384, 448, 464, 480, 496, 504, 508, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 335544320000000000000 * (1 - r * (cap7 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 335544320000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -864166497236614643712 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 1315542879887654125568 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -1764886804676286087168 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 2554125176745398108160 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -3920804452397872578560 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 4739099268283483815936 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -4015906328987867381760 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 2366499378951100563456 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -977672639969230233600 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 282947976540235269120 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -56362148650769323648 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 7395794645306471040 := by decide +kernel
  have h24 : coefZG par data 24 = 0 := by decide +kernel
  have h25 : coefZG par data 25 = -581794734760452304 := by decide +kernel
  have h26 : coefZG par data 26 = 0 := by decide +kernel
  have h27 : coefZG par data 27 = 21755180791378300 := by decide +kernel
  have h28 : coefZG par data 28 = 0 := by decide +kernel
  have h29 : coefZG par data 29 = -119660972905125 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 29 from rfl, sum_range_succ _ 29, sum_range_succ _ 28, sum_range_succ _ 27, sum_range_succ _ 26, sum_range_succ _ 25, sum_range_succ _ 24, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, cap7, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, leg12, leg13, leg14, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    cap7 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end cap7

end T22.Force
