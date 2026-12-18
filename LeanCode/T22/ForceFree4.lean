import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free4 (x : ℝ) := (4411356461279 / 5000000000000) + (6564733220243 / 10000000000000) * T22.Rank.Zonal.P 1 x + (4563535049277 / 10000000000000) * T22.Rank.Zonal.P 2 x + (2921966164063 / 10000000000000) * T22.Rank.Zonal.P 3 x + (1676131426719 / 10000000000000) * T22.Rank.Zonal.P 4 x + (410765430029 / 5000000000000) * T22.Rank.Zonal.P 5 x + (156489361079 / 5000000000000) * T22.Rank.Zonal.P 6 x + (14565444053 / 2000000000000) * T22.Rank.Zonal.P 7 x + (7169001977 / 10000000000000) * T22.Rank.Zonal.P 10 x + (677540913 / 1000000000000) * T22.Rank.Zonal.P 11 x

namespace free4
def par : PParams := ⟨23, 66, 66, 324, 8, 0, 0⟩
def data : ℕ := 0x800043ec0c730c83e00000000000000007ff9de6caf06c7ec60000000000000000803d79171e2d7ebd200000000000000007ea1a81abe944bfe2000000000000000084e47b0007786ca02000000000000000074766d6bb3a1c7c02000000000000000092fe24cda590270020000000000000000670e8503e87db200200000000000000009fcd16217bc7c00020000000000000000599d60867308c00020000000000000000a2b55a5591ca800020000000000000000688fded8bfe000002246139ca80000000
def cut : List ℕ := [128, 192, 200, 202, 203, 204, 208, 224, 256, 320, 336, 340, 344, 352, 384, 400, 408, 416, 448, 464, 480, 496, 504, 508, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 2621440000000000000 * (1 - r * (free4 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 2621440000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -6755545250908864512 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 10004017966555463680 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -11063793862255116288 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 9166048473871482880 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -7189411797769205760 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 5474287209727171584 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -3325427087442501888 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 1410167643589161600 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -394451536021737480 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 69212455107427060 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -6903065850732623 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 298724400837135 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 23 from rfl, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, free4, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free4 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end free4

end T22.Force
