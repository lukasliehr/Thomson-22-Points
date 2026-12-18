import T22.LocalAngleBd
import T22.LocalAngleChecked

/-! Lift the integer differential identities to polynomials over ℤ and
then evaluate on arbitrary real normalized coordinates. -/
namespace T22.Strong.Model
open Finset CAP.Wsos MvPolynomial
noncomputable section

abbrev Good (p : Poly) := Bd p (2^178) 34
abbrev Small (p : Poly) := Bd p (2^119) 31
abbrev Coord (p : Poly) := Bd p 159 1
private theorem b25 : Bd (25 : Poly) 25 0 := by simpa using Bd.natCast 25
private theorem b200 : Bd (200 : Poly) 200 0 := by simpa using Bd.natCast 200
theorem b4 : Bd (4 : Poly) 4 0 := by simpa using Bd.natCast 4
private theorem b2 : Bd (2 : Poly) 2 0 := by simpa using Bd.natCast 2
private theorem b800 : Bd (800 : Poly) 800 0 := by simpa using Bd.natCast 800

theorem coord (i : Fin 3) : Coord (aff (X i)) :=
  have h₁ : Bd (127:Poly) 127 1 := by simpa using (Bd.natCast 127).mono le_rfl (by decide : 0 ≤ 1)
  have h₂ : Bd (32:Poly) 32 0 := by simpa using Bd.natCast 32
  h₁.add (h₂.mul (Bd.X i))

variable {x y z p q : Poly}
theorem bd_disc (hx : Coord x) (hy : Coord y) (hz : Coord z) :
    Bd (disc x y z) (2^26) 3 :=
  have h₁ := (b200.pow 3).mono le_rfl (by decide : 0*3 ≤ 3)
  have h₂ := ((b2.mul hx).mul hy).mul hz
  have h₃ (X : Poly) (hX : Coord X) := (b200.mul (hX.pow 2)).mono le_rfl (by decide : 0+1*2 ≤ 3)
  (((((h₁.add h₂).sub (h₃ x hx)).sub (h₃ y hy)).sub (h₃ z hz))).mono (by decide) le_rfl

theorem bd_dEq (hx : Coord x) (hy : Coord y) (hz : Coord z) (u : Small p) (v : Small q) :
    Good (dEq x y z p q) :=
  have hh : Bd (gap x y z) (2^16) 2 :=
    ((hy.mul hz).sub ((b200.mul hx).mono le_rfl (by decide : 0+1 ≤ 2))).mono (by decide) le_rfl
  have h₁ := (b25.mul (bd_disc hx hy hz)).mul v
  have h₂ := ((b800.mul hh).mul u).mono le_rfl (by decide : 0+2+31 ≤ 34)
  (h₁.add h₂).mono (by decide) le_rfl

theorem bd_xEq (u : Small p) (v : Small q) : Good (xEq p q) :=
  ((b25.mul v).add (b4.mul u)).mono (by decide) (by decide)

theorem bd_yEq (hx : Coord x) (hy : Coord y) (hz : Coord z) (u : Small p) (v : Small q) :
    Good (yEq x y z p q) :=
  have h₀ := (b200.pow 2).mono le_rfl (by decide : 0*2 ≤ 2)
  have h₁ := (b25.mul (h₀.sub (hy.pow 2))).mul v
  have h₂ := (b4.mul (((b200.mul hz).mono le_rfl (by decide : 0+1 ≤ 2)).sub (hx.mul hy))).mul u
  (h₁.sub h₂).mono (by decide) (by decide)

theorem h_small (a : ℕ) : Small (h.val a (X 0) (X 1) (X 2)) :=
  bd_series h_size (by decide)
theorem g_small (a : ℕ) : Small (g.val a (X 0) (X 1) (X 2)) :=
  bd_series g_size (by decide)
theorem small_rem {t : Tensor} (hc : t.cost ≤ 2^86) (hd : t.degree ≤ 34) :
    Good (t.val 3 (X 0) (X 1) (X 2)) :=
  (bd_val _ _).mono ((Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide : 0 < 4) hd)).trans
    (by decide)) hd

private theorem shifted (n : ℕ) : (2:ℤ)^n = (↑(1 <<< n:ℕ):ℤ) := by
  rw [Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat]
theorem ev0 : ev layout (X 0:Poly) = x0 := by rw [ev,eval_X]; exact shifted W
theorem ev1 : ev layout (X 1:Poly) = y0 := by rw [ev,eval_X]; exact shifted (35*W)
theorem ev2 : ev layout (X 2:Poly) = z0 := by rw [ev,eval_X]; exact shifted (1225*W)

theorem apply_kron (t : Tensor) (a : ℕ) :
    ev layout (t.val a (X 0) (X 1) (X 2)) = kCalc t a := by
  rw [Tensor.map_val,kCalc,Tensor.calc_eq,ev0,ev1,ev2]

def sample (x y z : ℝ) : Poly →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) ![x,y,z]

theorem sample0 (x y z : ℝ) : sample x y z (X 0) = x := eval₂Hom_X' _ _ _
theorem sample1 (x y z : ℝ) : sample x y z (X 1) = y := eval₂Hom_X' _ _ _
theorem sample2 (x y z : ℝ) : sample x y z (X 2) = z := eval₂Hom_X' _ _ _

end
end T22.Strong.Model
