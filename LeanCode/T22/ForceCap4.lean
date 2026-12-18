import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def cap4 (x : ℝ) := (8816966229741 / 10000000000000) + (1309776216723 / 2000000000000) * T22.Rank.Zonal.P 1 x + (4541869941939 / 10000000000000) * T22.Rank.Zonal.P 2 x + (1449077201331 / 5000000000000) * T22.Rank.Zonal.P 3 x + (1653984996893 / 10000000000000) * T22.Rank.Zonal.P 4 x + (401470310541 / 5000000000000) * T22.Rank.Zonal.P 5 x + (301317158331 / 10000000000000) * T22.Rank.Zonal.P 6 x + (67621523839 / 10000000000000) * T22.Rank.Zonal.P 7 x + (3504252483 / 5000000000000) * T22.Rank.Zonal.P 10 x + (1418366551 / 2500000000000) * T22.Rank.Zonal.P 11 x

namespace cap4
def par : PParams := ⟨23, 65, 65, 323, 8, 0, 0⟩
def data : ℕ := 0x800038e014c16c8ac0000000000000001ffeb4c8de61ae357000000000000000080344cd27c7a81de40000000000000001fb4e6893d9523e510000000000000000843a72c9a9e89e6040000000000000001d7c055ea79ff3601000000000000000090ccce7895981d0040000000000000001a55338cb8a23d80100000000000000009dfe93c4210fb000400000000000000016b2eff0c630a00010000000000000000a22a177d84e0800040000000000000001a2b4c650bf20000112309ce540000000
def cut : List ℕ := [128, 192, 200, 202, 203, 204, 208, 224, 256, 320, 336, 344, 352, 384, 400, 416, 448, 464, 472, 480, 496, 504, 506, 508, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 1310720000000000000 * (1 - r * (cap4 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 1310720000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -3361265146825539584 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 4923611948358107136 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -5361676617028141056 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 4322654683523932160 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -3266908093768668160 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 2421138834313984512 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -1450111847234561280 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 609364270531034304 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -169108968895340760 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 29442331408401340 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -2913401088151125 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 125070144100629 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 23 from rfl, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, cap4, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    cap4 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end cap4

end T22.Force
