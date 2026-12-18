import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def cap1 (x : ℝ) := (4410751090251 / 5000000000000) + (6564458231911 / 10000000000000) * T22.Rank.Zonal.P 1 x + (2283147095053 / 5000000000000) * T22.Rank.Zonal.P 2 x + (2924014089747 / 10000000000000) * T22.Rank.Zonal.P 3 x + (1677829631493 / 10000000000000) * T22.Rank.Zonal.P 4 x + (205942149453 / 2500000000000) * T22.Rank.Zonal.P 5 x + (315294846249 / 10000000000000) * T22.Rank.Zonal.P 6 x + (75980416349 / 10000000000000) * T22.Rank.Zonal.P 7 x + (4001645501 / 10000000000000) * T22.Rank.Zonal.P 8 x

namespace cap1
def par : PParams := ⟨17, 63, 63, 255, 8, 0, 0⟩
def data : ℕ := 0x1ffff44a3ca6a414c0000000000000008006a218f8ca96010000000000000001fea1bc0e2a1fa9040000000000000008256d58271a0a9010000000000000001da66850a29e3500400000000000000097500387e03a200100000000000000016fd7197574a70004000000000000000a27c59b9e84100010000000000000001a23ce3ab4d68000448c273950000000
def cut : List ℕ := [128, 192, 200, 202, 203, 204, 208, 224, 256, 320, 336, 344, 348, 352, 384, 448, 456, 464, 480, 496, 500, 502, 504, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 327680000000000000 * (1 - r * (cap1 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 327680000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -844534377010626560 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 1242479874701033472 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -1298475752905973760 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 839923271563284480 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -338666480889730560 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 84278396150895744 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -12323868475394784 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 933538998602496 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -25750588798935 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 17 from rfl, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, cap1, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg8, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    cap1 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end cap1

end T22.Force
