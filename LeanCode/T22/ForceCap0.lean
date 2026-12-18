import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def cap0 (x : ℝ) := (1763208784043 / 2000000000000) + (6549986284909 / 10000000000000) * T22.Rank.Zonal.P 1 x + (2273242017401 / 5000000000000) * T22.Rank.Zonal.P 2 x + (2901881566141 / 10000000000000) * T22.Rank.Zonal.P 3 x + (414043875679 / 2500000000000) * T22.Rank.Zonal.P 4 x + (804887009251 / 10000000000000) * T22.Rank.Zonal.P 5 x + (75344856127 / 2500000000000) * T22.Rank.Zonal.P 6 x + (68234350351 / 10000000000000) * T22.Rank.Zonal.P 7 x + (7348749 / 39062500000) * T22.Rank.Zonal.P 8 x

namespace cap0
def par : PParams := ⟨17, 59, 59, 234, 7, 0, 0⟩
def data : ℕ := 0x1ffffa7eac099c84000000000000008004b44661b0647000000000000001fee25a3b5b0ea7400000000000000820cf0fe346aab1000000000000001dd8789f9ec07b0400000000000000960a3a36721bf0100000000000000174a17a1beaa900400000000000000a1e5f3d24f13001000000000000001a2b269d1908c00448c27395000000
def cut : List ℕ := [64, 96, 100, 102, 103, 104, 112, 128, 160, 168, 172, 174, 176, 192, 224, 226, 228, 232, 240, 248, 250, 251, 252, 256]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 20480000000000000 * (1 - r * (cap0 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 20480000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -52524960507160576 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 76332076797302784 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -78457901826092544 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 49629557003706240 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -19405195023216800 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 4617433199629656 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -628145565328050 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 41378571453219 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -756627197040 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 17 from rfl, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, cap0, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg8, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    cap0 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end cap0

end T22.Force
