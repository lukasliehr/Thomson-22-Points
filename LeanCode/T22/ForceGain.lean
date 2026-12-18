import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def gain (x : ℝ) := (352747616513 / 400000000000) + (6548821326221 / 10000000000000) * T22.Rank.Zonal.P 1 x + (4534277844517 / 10000000000000) * T22.Rank.Zonal.P 2 x + (288471261089 / 1000000000000) * T22.Rank.Zonal.P 3 x + (205729947609 / 1250000000000) * T22.Rank.Zonal.P 4 x + (25193880419 / 312500000000) * T22.Rank.Zonal.P 5 x + (155020710813 / 5000000000000) * T22.Rank.Zonal.P 6 x + (9184283593 / 1250000000000) * T22.Rank.Zonal.P 7 x + (719163353 / 500000000000) * T22.Rank.Zonal.P 10 x + (4614571309 / 2500000000000) * T22.Rank.Zonal.P 11 x + (11923830289 / 10000000000000) * T22.Rank.Zonal.P 12 x + (1931700689 / 5000000000000) * T22.Rank.Zonal.P 13 x

namespace gain
def par : PParams := ⟨27, 72, 72, 1103, 35, 0, 0⟩
def data : ℕ := 0x800008ec1094c4f05b8000000000000000007ffefb62e70e053f8b800000000000000000800d4def977b60dfc88000000000000000007f99748ad7aa8261f080000000000000000082051e0f265806f10080000000000000000079035e2b39218e118080000000000000000090e538028e50af200080000000000000000063651fd40619dbe000800000000000000000a1a15e2ee3a708800080000000000000000064600249010ede000080000000000000000091b49453f99a7c0000800000000000000000740875ac1ddb70000080000000000000000088da546294ac40000080000000000000000079e5bf8eb9fc4000008246139ca800000000
def cut : List ℕ := [18181464567]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 41943040000000000000 * (1 - r * (gain (1-r^2/2) + (233717980721 / 2000000000000))) :=
  have h0 : coefZG par data 0 = 41943040000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -112572100831277481984 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 163306260378672955392 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -220751346315700469760 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 326606766807946362880 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -509590661817379717120 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 620370337275627208704 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -527668802292799512576 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 311664859622996385792 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -128884529561666186880 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 37262237024270086400 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -7389128429724868112 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 958685729588830152 := by decide +kernel
  have h24 : coefZG par data 24 = 0 := by decide +kernel
  have h25 : coefZG par data 25 = -73356224409288821 := by decide +kernel
  have h26 : coefZG par data 26 = 0 := by decide +kernel
  have h27 : coefZG par data 27 = 2511355773251675 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 27 from rfl, sum_range_succ _ 27, sum_range_succ _ 26, sum_range_succ _ 25, sum_range_succ _ 24, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, gain, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, leg12, leg13, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ (18181464567 / 34359738368)) :
    gain (1-r^2/2) + (233717980721 / 2000000000000) ≤ r⁻¹ :=
  have lo : ((0:ℕ):ℝ) - par.off ≤ r * 2^par.s := by
    simpa [par] using (mul_pos hr (by positivity : (0:ℝ) < 2^35)).le
  have hi : r ≤ ((lastCut 0 cut : ℝ) - par.off) / 2 ^ par.s := by
    rw [show lastCut 0 cut = 18181464567 from rfl]
    norm_num [par]
    linarith
  have he := (checkPoly_sound par data 0 cut ok r
    ((div_le_iff₀ (by positivity : (0:ℝ) < 2^par.s)).mpr lo) hi).1
  have hq := he.trans_eq (eval r)
  (mul_le_mul_iff_right₀ hr).mp (by rw [mul_inv_cancel₀ hr.ne']; linarith only [hq])
end gain

end T22.Force
