import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def cap5 (x : ℝ) := (8816168114333 / 10000000000000) + (6546623713349 / 10000000000000) * T22.Rank.Zonal.P 1 x + (1134639279289 / 2500000000000) * T22.Rank.Zonal.P 2 x + (578893664343 / 2000000000000) * T22.Rank.Zonal.P 3 x + (825358056543 / 5000000000000) * T22.Rank.Zonal.P 4 x + (400289339897 / 5000000000000) * T22.Rank.Zonal.P 5 x + (150031339979 / 5000000000000) * T22.Rank.Zonal.P 6 x + (67162335759 / 10000000000000) * T22.Rank.Zonal.P 7 x + (7052456701 / 10000000000000) * T22.Rank.Zonal.P 10 x + (5665379351 / 10000000000000) * T22.Rank.Zonal.P 11 x

namespace cap5
def par : PParams := ⟨23, 67, 67, 325, 8, 0, 0⟩
def data : ℕ := 0x800038cb53d105cab00000000000000001ffeb51d78e25a8a040000000000000000803445116e398a43100000000000000001fb4e9c9ef6ae35a040000000000000000843aad3f71afc0e0100000000000000001d7bb8f94c43f51004000000000000000090cdfefc0641b700100000000000000001a566c74ef6454800400000000000000009decde9c41ee40001000000000000000016b91e1e17856800040000000000000000a219d2acfe7c0000100000000000000001a2c4f1fb44780000448c2739500000000
def cut : List ℕ := [128, 192, 200, 202, 203, 204, 208, 224, 256, 320, 336, 344, 352, 384, 400, 416, 448, 464, 472, 480, 496, 504, 506, 508, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 5242880000000000000 * (1 - r * (cap5 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 5242880000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -13435957365284274176 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 19657813697224507392 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -21391038563050782720 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 17250744674448179200 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -13056622935747686400 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 9687233865781721088 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -5803135331599474176 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 2437971302422546176 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -676321430897661120 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 117701119639835160 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -11641976532545216 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 499567485791829 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 23 from rfl, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, cap5, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    cap5 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end cap5

end T22.Force
