import T22.ForceLegendre
import CAP.UniPos.PolySound

noncomputable section
namespace T22.Force
open T22.Rank.Zonal
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open CAP.UniPos Finset

def free11 (x : ℝ) := (8833101207481 / 10000000000000) + (823469873133 / 1250000000000) * T22.Rank.Zonal.P 1 x + (1146959373723 / 2500000000000) * T22.Rank.Zonal.P 2 x + (2941355877057 / 10000000000000) * T22.Rank.Zonal.P 3 x + (1696118698087 / 10000000000000) * T22.Rank.Zonal.P 4 x + (843807762743 / 10000000000000) * T22.Rank.Zonal.P 5 x + (332388952973 / 10000000000000) * T22.Rank.Zonal.P 6 x + (319681221 / 39062500000) * T22.Rank.Zonal.P 7 x + (19185862247 / 10000000000000) * T22.Rank.Zonal.P 10 x + (5574437229 / 2000000000000) * T22.Rank.Zonal.P 11 x + (22214070769 / 10000000000000) * T22.Rank.Zonal.P 12 x + (5488985411 / 5000000000000) * T22.Rank.Zonal.P 13 x + (1381666417 / 5000000000000) * T22.Rank.Zonal.P 14 x

namespace free11
def par : PParams := ⟨29, 75, 75, 399, 8, 0, 0⟩
def data : ℕ := 0x1fffff3b14bf330caa0c000000000000000000800062d40ae124f01d10000000000000000001ffe994faebf7013f5240000000000000000008030943b59c827e2a010000000000000000001fba1402d9985400360400000000000000000084656bc4f120559e6010000000000000000001cd5a2967d5bc3c790040000000000000000009a47bcd14fc50ee0001000000000000000000163d299ec82746aa0004000000000000000000a8cd52b720ef8ea000100000000000000000018a11def9c86671000040000000000000000008f6651ef9e04ec000010000000000000000001e162b7ecc777000000400000000000000000084b4fc52ed4670000010000000000000000001f42eb077cb53000000409184e72a000000000
def cut : List ℕ := [128, 192, 200, 201, 202, 204, 208, 224, 256, 288, 304, 320, 352, 368, 384, 416, 432, 448, 464, 480, 496, 504, 512]
theorem ok : checkPoly par data 0 cut = true := by decide +kernel
theorem eval (r : ℝ) :
    pEvalG par data r = 167772160000000000000 * (1 - r * (free11 (1-r^2/2) + 0)) :=
  have h0 : coefZG par data 0 = 167772160000000000000 := by decide +kernel
  have h1 : coefZG par data 1 = -435993216495428567040 := by decide +kernel
  have h2 : coefZG par data 2 = 0 := by decide +kernel
  have h3 : coefZG par data 3 = 694626928758710337536 := by decide +kernel
  have h4 : coefZG par data 4 = 0 := by decide +kernel
  have h5 : coefZG par data 5 = -1129471303614203953152 := by decide +kernel
  have h6 : coefZG par data 6 = 0 := by decide +kernel
  have h7 : coefZG par data 7 = 2272592789060735467520 := by decide +kernel
  have h8 : coefZG par data 8 = 0 := by decide +kernel
  have h9 : coefZG par data 9 = -4350856119030290186240 := by decide +kernel
  have h10 : coefZG par data 10 = 0 := by decide +kernel
  have h11 : coefZG par data 11 = 6021318816210668027904 := by decide +kernel
  have h12 : coefZG par data 12 = 0 := by decide +kernel
  have h13 : coefZG par data 13 = -5761926798215909916672 := by decide +kernel
  have h14 : coefZG par data 14 = 0 := by decide +kernel
  have h15 : coefZG par data 15 = 3878276660234412294144 := by decide +kernel
  have h16 : coefZG par data 16 = 0 := by decide +kernel
  have h17 : coefZG par data 17 = -1868574219308089413120 := by decide +kernel
  have h18 : coefZG par data 18 = 0 := by decide +kernel
  have h19 : coefZG par data 19 = 648761021240684901120 := by decide +kernel
  have h20 : coefZG par data 20 = 0 := by decide +kernel
  have h21 : coefZG par data 21 = -161228766385086134592 := by decide +kernel
  have h22 : coefZG par data 22 = 0 := by decide +kernel
  have h23 : coefZG par data 23 = 28003904537359226112 := by decide +kernel
  have h24 : coefZG par data 24 = 0 := by decide +kernel
  have h25 : coefZG par data 25 = -3230780949901705564 := by decide +kernel
  have h26 : coefZG par data 26 = 0 := by decide +kernel
  have h27 : coefZG par data 27 = 222541527277601000 := by decide +kernel
  have h28 : coefZG par data 28 = 0 := by decide +kernel
  have h29 : coefZG par data 29 = -6928469873027775 := by decide +kernel
  by
    unfold pEvalG
    rw [show par.n = 29 from rfl, sum_range_succ _ 29, sum_range_succ _ 28, sum_range_succ _ 27, sum_range_succ _ 26, sum_range_succ _ 25, sum_range_succ _ 24, sum_range_succ _ 23, sum_range_succ _ 22, sum_range_succ _ 21, sum_range_succ _ 20, sum_range_succ _ 19, sum_range_succ _ 18, sum_range_succ _ 17, sum_range_succ _ 16, sum_range_succ _ 15, sum_range_succ _ 14, sum_range_succ _ 13, sum_range_succ _ 12, sum_range_succ _ 11, sum_range_succ _ 10, sum_range_succ _ 9, sum_range_succ _ 8, sum_range_succ _ 7, sum_range_succ _ 6, sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0, sum_range_zero]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, free11, leg1, leg2, leg3, leg4, leg5, leg6, leg7, leg10, leg11, leg12, leg13, leg14, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    ring

theorem bound (r : ℝ) (hr : 0 < r) (hu : r ≤ 2) :
    free11 (1-r^2/2) + 0 ≤ r⁻¹ :=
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
end free11

end T22.Force
