import T22.ChartHeightRect
import T22.LocalAngleBd

/-! Coefficient bounds on the squared height numerator and its remainder. -/
noncomputable section
namespace T22.Price.Chart.Fit.Height
open Finset MvPolynomial
open CAP.Wsos (Poly Bd ev tV)
set_option exponentiation.threshold 512
set_option maxHeartbeats 300000

theorem tensor_bound (A : Tensor) (n : ℕ) (hs : A.size ≤ n+1) :
    Bd (A.val (X 0) (X 1) (X 2)) (A.cost * 3^(3*n)) (3*n) := by
  simp only [Tensor.val,Tensor.cost,Strong.Model.sumN_eq,sum_mul]
  refine Bd.sum _ _ _ _ fun k hk => Bd.sum _ _ _ _ fun j hj => Bd.sum _ _ _ _ fun i hi => ?_
  have hd : i+j+k ≤ 3*n := by
    simp only [mem_range] at hi hj hk
    omega
  have hz : Bd (A.coeff i j k : Poly) (A.coeff i j k).natAbs 0 :=
    (Bd.C (Int.abs_eq_natAbs _).le).congr
      (by simpa only [Int.cast_id] using map_intCast (C : ℤ →+* Poly) (A.coeff i j k))
  have hb := (((hz.mul (CAP.Wsos.tV_bd' 0 i)).mul
    (CAP.Wsos.tV_bd' 1 j)).mul (CAP.Wsos.tV_bd' 2 k))
  refine hb.mono ?_ (by omega)
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add,← add_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)

abbrev arg (x : Poly) := Bd x 1000000 1

theorem scalar_bound (n : ℕ) : Bd (n:Poly) n 0 := by simpa using Bd.natCast n

theorem affine (a b : ℕ) (i : Fin 3) (e : a + b ≤ 1000000) :
    arg ((a:Poly) + (b:Poly) * X i) :=
  (((scalar_bound a).mono le_rfl (Nat.zero_le 1)).add
    ((scalar_bound b).mul (Bd.X i))).mono (by simpa using e) le_rfl

theorem affine_x (d : Fin 3) (i : Fin 3) : arg (ax d (X i)) :=
  if e : d = 0 then by rw [ax,if_pos e]; exact affine 635000 160000 i (by decide)
  else by rw [ax,if_neg e]; exact affine 404989 70011 i (by decide)

theorem affine_y (d : Fin 3) (i : Fin 3) : arg (byz d (X i)) :=
  if e : d = 0 then by rw [byz,if_pos e]; exact affine 635000 160000 i (by decide)
  else by rw [byz,if_neg e]; exact affine 655000 140000 i (by decide)

theorem side_bound (d : Fin 3) : arg (side d (X 0) (X 1)) :=
  if e : d = 2 then by rw [side,if_pos e]; exact affine_y d 1
  else by rw [side,if_neg e]; exact affine_x d 0

private theorem bmil : Bd (1000000:Poly) 1000000 0 := scalar_bound _
private theorem b2 : Bd (2:Poly) 2 0 := scalar_bound _
private theorem b32 : Bd (32:Poly) 32 0 := scalar_bound _

theorem disc_bound {x y z : Poly} (hx : arg x) (hy : arg y) (hz : arg z) :
    Bd (disc x y z) (6*1000000^3) 3 :=
  have h₁ := (bmil.pow 3).mono le_rfl (by decide : 0*3 ≤ 3)
  have h₂ := ((b2.mul hx).mul hy).mul hz
  have h₃ (X : Poly) (hX : arg X) := (bmil.mul (hX.pow 2)).mono le_rfl (by decide : 0+1*2 ≤ 3)
  (((((h₁.add h₂).sub (h₃ x hx)).sub (h₃ y hy)).sub (h₃ z hz))).mono (by decide) le_rfl

theorem square_bd (d : Fin 3) (hm : (model d).cost ≤ 2^54) :
    Bd (square d (X 0) (X 1) (X 2) ((model d).val (X 0) (X 1) (X 2))) (2^317) 68 :=
  have bm := (tensor_bound (model d) 11 le_rfl).mono
    (Nat.mul_le_mul_right _ hm) le_rfl
  have h₁ := bmil.mul (((bmil.pow 2).mono le_rfl (by decide : 0*2 ≤ 2)).sub ((side_bound d).pow 2))
  have h₂ := (b2.pow 104).mul (disc_bound (affine_x d 0) (affine_y d 1) (affine_y d 2))
  (b32.mul ((h₁.mul (bm.pow 2)).sub (h₂.mono le_rfl
    (by decide : 0*104+3 ≤ 0+2+(3*11)*2)))).mono (by decide +kernel) le_rfl

theorem error_bd (d : Fin 3) (hr : (error d).cost ≤ 2^151) :
    Bd ((error d).val (X 0) (X 1) (X 2)) (2^317) 72 :=
  (tensor_bound (error d) 24 le_rfl).mono
    ((Nat.mul_le_mul_right _ hr).trans (by decide +kernel)) le_rfl

theorem rect_of_bd {p : Poly} {B n : ℕ} (h : Bd p B n) : Rect p n :=
  fun i => (degreeOf_le_totalDegree _ i).trans h.totalDegree_le

theorem square_rect (d : Fin 3) :
    Rect (square d (X 0) (X 1) (X 2) ((model d).val (X 0) (X 1) (X 2))) 24 :=
  have h₁ := bmil.mul (((bmil.pow 2).mono le_rfl (by decide : 0*2 ≤ 2)).sub ((side_bound d).pow 2))
  have h₂ := (b2.pow 104).mul (disc_bound (affine_x d 0) (affine_y d 1) (affine_y d 2))
  fun i =>
    have bm := (degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 (tensor_rect (model d) 11 le_rfl i))
    have e := (degreeOf_mul_le i _ _).trans (Nat.add_le_add (rect_of_bd h₁ i) bm)
    have f := (degreeOf_sub_le i _ _).trans (max_le e ((rect_of_bd h₂ i).trans (by decide)))
    (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (rect_of_bd b32 i) f)

end T22.Price.Chart.Fit.Height
