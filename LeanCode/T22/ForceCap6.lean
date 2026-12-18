import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def cap6 (x : ℝ) := (551412746901 / 625000000000) + (3280032861949 / 5000000000000) * T22.Rank.Zonal.P 1 x + (1137812139801 / 2500000000000) * T22.Rank.Zonal.P 2 x + (290384923509 / 1000000000000) * T22.Rank.Zonal.P 3 x + (1662594222037 / 10000000000000) * T22.Rank.Zonal.P 4 x + (408622852301 / 5000000000000) * T22.Rank.Zonal.P 5 x + (315163738711 / 10000000000000) * T22.Rank.Zonal.P 6 x + (37440656731 / 5000000000000) * T22.Rank.Zonal.P 7 x + (143583757 / 100000000000) * T22.Rank.Zonal.P 10 x + (18123313803 / 10000000000000) * T22.Rank.Zonal.P 11 x + (2865212777 / 2500000000000) * T22.Rank.Zonal.P 12 x + (112527577 / 312500000000) * T22.Rank.Zonal.P 13 x + (13364521 / 5000000000000) * T22.Rank.Zonal.P 14 x

namespace cap6
def par : PParams := ⟨29, 74, 74, 398, 8, 0, 0⟩
def data : ℕ := 0x7ffffff0c31306945e6000000000000000000800009fb869df950e120000000000000000007ffef765a37328906e2000000000000000000800d16e51e7c4a106820000000000000000007f9c7ad446f267ca10200000000000000000081f2c18309ad4a700020000000000000000007947077fca497c288020000000000000000009040b8aa1d9780500020000000000000000006472f71c96c9f350002000000000000000000a07a0242a6389540002000000000000000000652c170ed1390280002000000000000000000916c7062bd4fe8000020000000000000000007402c1727f3a700000200000000000000000088eb1b3176a220000020000000000000000007a24d946c623c00000209184e72a000000000
def cut : List ℕ := [128, 192, 200, 202, 203, 204, 208, 224, 256, 320, 328, 336, 352, 368, 384, 448, 464, 480, 496, 504, 508, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 167772160000000000000 * (1 - r * (cap6 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 167772160000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -432100932680513748992 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 658060565594226294784 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -884649452540667101184 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 1285634012687116533760 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -1979540262545029201920 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 2396349892251870363648 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -2032898850361349160960 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 1199246278550270066688 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -496036034030576033280 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 143756602315914199040 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -28684744221817624512 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 3772772364310823328 := by decide +kernel
  have h24 : coefZG par data 24 = 0 := by decide +kernel
  have h25 : coefZG par data 25 = -297916464568843848 := by decide +kernel
  have h26 : coefZG par data 26 = 0 := by decide +kernel
  have h27 : coefZG par data 27 = 11239321539789700 := by decide +kernel
  have h28 : coefZG par data 28 = 0 := by decide +kernel
  have h29 : coefZG par data 29 = -67017392893575 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 29 from rfl, sum_range_succ _ 29, sum_range_succ _ 28, sum_range_succ _ 27, sum_range_succ _ 26, sum_range_succ _ 25, sum_range_succ _ 24, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, cap6, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, leg12, leg13, leg14, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    cap6 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end cap6

end T22.Force
