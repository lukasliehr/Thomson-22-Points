import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free5 (x : ℝ) := (1102943121797 / 1250000000000) + (25652734037 / 39062500000) * T22.Rank.Zonal.P 1 x + (2283525261803 / 5000000000000) * T22.Rank.Zonal.P 2 x + (731481352059 / 2500000000000) * T22.Rank.Zonal.P 3 x + (419898640111 / 2500000000000) * T22.Rank.Zonal.P 4 x + (206021124881 / 2500000000000) * T22.Rank.Zonal.P 5 x + (19643709291 / 625000000000) * T22.Rank.Zonal.P 6 x + (73381389243 / 10000000000000) * T22.Rank.Zonal.P 7 x + (1760245589 / 2500000000000) * T22.Rank.Zonal.P 10 x + (3341670391 / 5000000000000) * T22.Rank.Zonal.P 11 x

namespace free5
def par : PParams := ⟨23, 66, 66, 301, 7, 0, 0⟩
def data : ℕ := 0x800042ffc4f2fafd600000000000000007ff9f41304101b0ba0000000000000000803c9cd13a1510a0200000000000000007ea6a1a4f08a85142000000000000000084d28578322c5ee02000000000000000074a02412b0433bc02000000000000000092c0f1fdbbe42a002000000000000000067416cdc9c51d200200000000000000009fc0c76f37ed000020000000000000000598c1d6ff079400020000000000000000a2c59ed0cf55000020000000000000000688b99671d6900002246139ca80000000
def cut : List ℕ := [64, 96, 100, 101, 102, 104, 112, 128, 160, 168, 170, 172, 176, 192, 200, 208, 224, 232, 240, 248, 250, 252, 256]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 2621440000000000000 * (1 - r * (free5 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 2621440000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -6760354267973550080 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 10022333549481558016 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -11083229216506576896 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 9152191564791152640 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -7132097130763171840 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 5405383841169844224 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -3278461877984891136 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 1389947490181151616 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -388850448638274480 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 68243684156785280 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -6807849309017042 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 294665153407989 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 23 from rfl, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, free5, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free5 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end free5

end T22.Force
