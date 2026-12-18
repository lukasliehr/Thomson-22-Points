import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def cap2 (x : ℝ) := (4408247734983 / 5000000000000) + (6547564457633 / 10000000000000) * T22.Rank.Zonal.P 1 x + (453987328177 / 1000000000000) * T22.Rank.Zonal.P 2 x + (579187110471 / 2000000000000) * T22.Rank.Zonal.P 3 x + (1652044474031 / 10000000000000) * T22.Rank.Zonal.P 4 x + (801513978047 / 10000000000000) * T22.Rank.Zonal.P 5 x + (300552909959 / 10000000000000) * T22.Rank.Zonal.P 6 x + (8411778309 / 1250000000000) * T22.Rank.Zonal.P 7 x + (1782946133 / 2500000000000) * T22.Rank.Zonal.P 10 x + (2888871073 / 5000000000000) * T22.Rank.Zonal.P 11 x

namespace cap2
def par : PParams := ⟨23, 66, 66, 324, 8, 0, 0⟩
def data : ℕ := 0x800039ebb0757914e00000000000000007ffabad8a6758b06a0000000000000000803541bda7578ee8200000000000000007ece1ea180bfd65c20000000000000000844e154eba2d0e002000000000000000075c2abf8354e8fc02000000000000000091101061ad24380020000000000000000691915bed6757e00200000000000000009e17067359e3a000200000000000000005ad03a202228e00020000000000000000a22198a65c9d80002000000000000000068af93936ed100002246139ca80000000
def cut : List ℕ := [128, 192, 200, 202, 203, 204, 208, 224, 256, 320, 336, 344, 352, 384, 400, 408, 416, 448, 464, 472, 480, 496, 504, 506, 508, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 2621440000000000000 * (1 - r * (cap2 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 2621440000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -6719847498228957184 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 9837658847227281408 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -10718311474395906048 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 8672835352405114880 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -6601055516274329600 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 4918002839899398144 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -2951353225603039488 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 1240835408841160704 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -344390655499347600 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 59961826311289760 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -5933640767362022 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 254737762346067 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 23 from rfl, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, cap2, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    cap2 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end cap2

end T22.Force
