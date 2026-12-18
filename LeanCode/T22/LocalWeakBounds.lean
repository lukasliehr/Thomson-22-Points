import T22.LocalWeakChain
import T22.LocalWeakModel

namespace T22.Weak.Model
open T22.Strong.Model MvPolynomial Finset CAP.Wsos
noncomputable section

abbrev Good (p : Poly) := Bd p (2^237) 54
abbrev Small (p : Poly) := Bd p (2^161) 51
abbrev Coord (p : Poly) := Bd p 1590000 1
abbrev Width (p : Poly) := Bd p 280000 0

private theorem cQ : Bd (2000000:Poly) 2000000 0 := by simpa using Bd.natCast 2000000
private theorem c2 : Bd (2:Poly) 2 0 := by simpa using Bd.natCast 2
theorem c16 : Bd (16:Poly) 16 0 := by simpa using Bd.natCast 16
theorem wx : Width 140022 :=
  (by simpa using Bd.natCast 140022 : Bd (140022 : Poly) 140022 0).mono (by decide) le_rfl
theorem wy : Width 280000 := by simpa using Bd.natCast 280000

theorem cx (i : Fin 3) : Coord (ax (X i)) :=
  have h₁ : Bd (809978:Poly) 809978 1 := by simpa using (Bd.natCast 809978).mono le_rfl (by decide : 0 ≤ 1)
  (h₁.add (wx.mul (Bd.X i))).mono (by decide) le_rfl

theorem cy (i : Fin 3) : Coord (ay (X i)) :=
  have h₁ : Bd (1310000:Poly) 1310000 1 := by simpa using (Bd.natCast 1310000).mono le_rfl (by decide : 0 ≤ 1)
  h₁.add (wy.mul (Bd.X i))

variable {a x y z p q : Poly}

theorem bd_ds (hx : Coord x) (hy : Coord y) (hz : Coord z) :
    Bd (ds x y z) (2^67) 3 :=
  have h₁ := (cQ.pow 3).mono le_rfl (by decide : 0*3 ≤ 3)
  have h₂ := ((c2.mul hx).mul hy).mul hz
  have h₃ (X : Poly) (hX : Coord X) := (cQ.mul (hX.pow 2)).mono le_rfl (by decide : 0+1*2 ≤ 3)
  (((((h₁.add h₂).sub (h₃ x hx)).sub (h₃ y hy)).sub (h₃ z hz))).mono (by decide) le_rfl

theorem bd_rs (ha : Width a) (hx : Coord x) (hy : Coord y) (hz : Coord z) (u : Small p) (v : Small q) :
    Good (rs a x y z p q) :=
  have hh := (hy.mul hz).sub ((cQ.mul hx).mono le_rfl (by decide : 0+1 ≤ 2))
  have h₁ := (bd_ds hx hy hz).mul v
  have h₂ := ((ha.mul hh).mul u).mono le_rfl (by decide : 0+2+51 ≤ 54)
  (h₁.add h₂).mono (by decide) le_rfl

theorem bd_xs (ha : Width a) (u : Small p) (v : Small q) : Good (xs a p q) :=
  ((cQ.mul v).add (ha.mul u)).mono (by decide) (by decide)

theorem bd_ys (ha : Width a) (hx : Coord x) (hy : Coord y) (hz : Coord z) (u : Small p) (v : Small q) :
    Good (ys a x y z p q) :=
  have h₀ := (cQ.pow 2).mono le_rfl (by decide : 0*2 ≤ 2)
  have h₁ := (cQ.mul (h₀.sub (hy.pow 2))).mul v
  have h₂ := (ha.mul (((cQ.mul hz).mono le_rfl (by decide : 0+1 ≤ 2)).sub (hx.mul hy))).mul u
  (h₁.sub h₂).mono (by decide) (by decide)

theorem small {t : Tensor} (hc : cost t ≤ 2^59) (hd : t.degree ≤ 51) (a : ℕ) :
    Small (t.val a (X 0) (X 1) (X 2)) :=
  have ht : t.cost ≤ 2^59 := by rw [←cost_eq]; exact hc
  (bd_val t a).mono ((Nat.mul_le_mul ht (Nat.pow_le_pow_right (by decide : 0 < 4) hd)).trans
    (by decide)) hd

theorem remainder {t : Tensor} (hc : cost t ≤ 2^92) (hd : t.degree ≤ 54) :
    Good (t.val 3 (X 0) (X 1) (X 2)) :=
  have ht : t.cost ≤ 2^92 := by rw [←cost_eq]; exact hc
  (bd_val t 3).mono ((Nat.mul_le_mul ht (Nat.pow_le_pow_right (by decide : 0 < 4) hd)).trans
    (by decide)) hd

def frame : Params := ⟨240,55,3025,163351,54,0,0,0,0,0,0,0,0,0,0⟩

theorem distinct : LayoutInj 54 55 3025 :=
  fun a b c a' b' c' h h' he =>
    have h₀ : a = a' := by omega
    have h₁ : b = b' := by omega
    ⟨h₀,h₁,by omega⟩

theorem recover (hp : Good p) (hq : Good q) (he : ev frame p = ev frame q) : p = q :=
  sub_eq_zero.mp (kron_zero frame distinct (by decide) (by decide) (by decide) (by decide)
    (hp.sub hq) (by decide) (by rw [map_sub,he,sub_self]))

private theorem shifted (n : ℕ) : (2:ℤ)^n = (↑(1 <<< n:ℕ):ℤ) := by
  rw [Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat]

set_option maxRecDepth 30000
theorem at_x : ev frame (X 0:Poly) = xk := by rw [ev,eval_X]; exact shifted w
theorem at_y : ev frame (X 1:Poly) = yk := by rw [ev,eval_X]; exact shifted (55*w)
theorem at_z : ev frame (X 2:Poly) = zk := by rw [ev,eval_X]; exact shifted (3025*w)

theorem lift_kron (t : Tensor) (a : ℕ) :
    ev frame (t.val a (X 0:Poly) (X 1) (X 2)) = kronVal t a := by
  rw [Tensor.map_val,calc_eq,at_x,at_y,at_z]

end
end T22.Weak.Model
