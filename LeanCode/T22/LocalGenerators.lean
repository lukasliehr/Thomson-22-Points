import T22.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Three signed permutations that stabilize the whole parameter family.
Adapted to this orbit order from the explicit generator proof for 18 points. -/
noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace

def permR : Equiv.Perm (Fin 22) where
  toFun := ![17,9,1,7,18,20,0,11,5,2,14,3,21,13,15,10,4,6,16,12,8,19]
  invFun := ![6,2,9,11,16,8,17,3,20,1,15,7,19,13,10,14,18,0,4,21,5,12]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def mapR : V →ₗ[ℝ] V where
  toFun x := !₂[x 1,x 2,x 0]
  map_add' x y := PiLp.ext fun k => by fin_cases k <;> simp
  map_smul' t x := PiLp.ext fun k => by fin_cases k <;> simp

private theorem innerR (x y : V) : ⟪mapR x,mapR y⟫ = ⟪x,y⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mapR]
  ring

def R : V ≃ₗᵢ[ℝ] V :=
  (mapR.isometryOfInner innerR).toLinearIsometryEquiv rfl

theorem R_apply (x : V) : R x = !₂[x 1,x 2,x 0] := rfl

private theorem stepR (x y z a b c : ℝ)
    (h : y = a ∧ z = b ∧ x = c) :
    R !₂[x,y,z] = !₂[a,b,c] :=
  by rw [← h.1, ← h.2.1, ← h.2.2]; rfl

set_option maxHeartbeats 1000000 in
theorem R_P (s : ℝ) (i : Fin 22) : R (P s i) = P s (permR i) :=
  let u := (Real.sqrt (2 + s^2))⁻¹
  let v := (Real.sqrt 3)⁻¹
  let w := s*u
  by
    fin_cases i
    · exact stepR 1 0 0 0 0 1 (by simp)
    · exact stepR (-u) w u w u (-u) (by simp)
    · exact stepR u (-u) w (-u) w u (by simp)
    · exact stepR (-1) 0 0 0 0 (-1) (by simp)
    · exact stepR (-u) (-w) (-u) (-w) (-u) (-u) (by simp)
    · exact stepR v (-v) (-v) (-v) (-v) v (by simp)
    · exact stepR 0 1 0 1 0 0 (by simp)
    · exact stepR 0 0 (-1) 0 (-1) 0 (by simp)
    · exact stepR (-v) v (-v) v (-v) (-v) (by simp)
    · exact stepR w u (-u) u (-u) w (by simp)
    · exact stepR w (-u) u (-u) u w (by simp)
    · exact stepR 0 (-1) 0 (-1) 0 0 (by simp)
    · exact stepR u (-w) u (-w) u u (by simp)
    · exact stepR v v v v v v (by simp)
    · exact stepR (-u) u w u w (-u) (by simp)
    · exact stepR u w (-u) w (-u) u (by simp)
    · exact stepR (-u) (-u) (-w) (-u) (-w) (-u) (by simp)
    · exact stepR 0 0 1 0 1 0 (by simp)
    · exact stepR (-w) (-u) (-u) (-u) (-u) (-w) (by simp)
    · exact stepR u u (-w) u (-w) u (by simp)
    · exact stepR (-v) (-v) v (-v) v (-v) (by simp)
    · exact stepR (-w) u u u u (-w) (by simp)

def permD : Equiv.Perm (Fin 22) where
  toFun := ![0,4,19,3,1,13,11,17,20,10,9,6,15,5,16,12,14,7,21,2,8,18]
  invFun := ![0,4,19,3,1,13,11,17,20,10,9,6,15,5,16,12,14,7,21,2,8,18]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def mapD : V →ₗ[ℝ] V where
  toFun x := !₂[x 0,-x 1,-x 2]
  map_add' x y := PiLp.ext fun k => by fin_cases k <;> simp <;> ring
  map_smul' t x := PiLp.ext fun k => by fin_cases k <;> simp

private theorem innerD (x y : V) : ⟪mapD x,mapD y⟫ = ⟪x,y⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mapD]

def D : V ≃ₗᵢ[ℝ] V :=
  (mapD.isometryOfInner innerD).toLinearIsometryEquiv rfl

theorem D_apply (x : V) : D x = !₂[x 0,-x 1,-x 2] := rfl

private theorem stepD (x y z a b c : ℝ)
    (h : x = a ∧ -y = b ∧ -z = c) :
    D !₂[x,y,z] = !₂[a,b,c] :=
  by rw [← h.1, ← h.2.1, ← h.2.2]; rfl

set_option maxHeartbeats 1000000 in
theorem D_P (s : ℝ) (i : Fin 22) : D (P s i) = P s (permD i) :=
  let u := (Real.sqrt (2 + s^2))⁻¹
  let v := (Real.sqrt 3)⁻¹
  let w := s*u
  by
    fin_cases i
    · exact stepD 1 0 0 1 0 0 (by simp)
    · exact stepD (-u) w u (-u) (-w) (-u) (by simp)
    · exact stepD u (-u) w u u (-w) (by simp)
    · exact stepD (-1) 0 0 (-1) 0 0 (by simp)
    · exact stepD (-u) (-w) (-u) (-u) w u (by simp)
    · exact stepD v (-v) (-v) v v v (by simp)
    · exact stepD 0 1 0 0 (-1) 0 (by simp)
    · exact stepD 0 0 (-1) 0 0 1 (by simp)
    · exact stepD (-v) v (-v) (-v) (-v) v (by simp)
    · exact stepD w u (-u) w (-u) u (by simp)
    · exact stepD w (-u) u w u (-u) (by simp)
    · exact stepD 0 (-1) 0 0 1 0 (by simp)
    · exact stepD u (-w) u u w (-u) (by simp)
    · exact stepD v v v v (-v) (-v) (by simp)
    · exact stepD (-u) u w (-u) (-u) (-w) (by simp)
    · exact stepD u w (-u) u (-w) u (by simp)
    · exact stepD (-u) (-u) (-w) (-u) u w (by simp)
    · exact stepD 0 0 1 0 0 (-1) (by simp)
    · exact stepD (-w) (-u) (-u) (-w) u u (by simp)
    · exact stepD u u (-w) u (-u) w (by simp)
    · exact stepD (-v) (-v) v (-v) v (-v) (by simp)
    · exact stepD (-w) u u (-w) (-u) (-u) (by simp)

def permH : Equiv.Perm (Fin 22) where
  toFun := ![7,1,18,17,12,5,6,0,13,19,16,11,4,8,21,15,10,3,2,9,20,14]
  invFun := ![7,1,18,17,12,5,6,0,13,19,16,11,4,8,21,15,10,3,2,9,20,14]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def mapH : V →ₗ[ℝ] V where
  toFun x := !₂[-x 2,x 1,-x 0]
  map_add' x y := PiLp.ext fun k => by fin_cases k <;> simp <;> ring
  map_smul' t x := PiLp.ext fun k => by fin_cases k <;> simp

private theorem innerH (x y : V) : ⟪mapH x,mapH y⟫ = ⟪x,y⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mapH]
  ring

def H : V ≃ₗᵢ[ℝ] V :=
  (mapH.isometryOfInner innerH).toLinearIsometryEquiv rfl

theorem H_apply (x : V) : H x = !₂[-x 2,x 1,-x 0] := rfl

private theorem stepH (x y z a b c : ℝ)
    (h : -z = a ∧ y = b ∧ -x = c) :
    H !₂[x,y,z] = !₂[a,b,c] :=
  by rw [← h.1, ← h.2.1, ← h.2.2]; rfl

set_option maxHeartbeats 1000000 in
theorem H_P (s : ℝ) (i : Fin 22) : H (P s i) = P s (permH i) :=
  let u := (Real.sqrt (2 + s^2))⁻¹
  let v := (Real.sqrt 3)⁻¹
  let w := s*u
  by
    fin_cases i
    · exact stepH 1 0 0 0 0 (-1) (by simp)
    · exact stepH (-u) w u (-u) w u (by simp)
    · exact stepH u (-u) w (-w) (-u) (-u) (by simp)
    · exact stepH (-1) 0 0 0 0 1 (by simp)
    · exact stepH (-u) (-w) (-u) u (-w) u (by simp)
    · exact stepH v (-v) (-v) v (-v) (-v) (by simp)
    · exact stepH 0 1 0 0 1 0 (by simp)
    · exact stepH 0 0 (-1) 1 0 0 (by simp)
    · exact stepH (-v) v (-v) v v v (by simp)
    · exact stepH w u (-u) u u (-w) (by simp)
    · exact stepH w (-u) u (-u) (-u) (-w) (by simp)
    · exact stepH 0 (-1) 0 0 (-1) 0 (by simp)
    · exact stepH u (-w) u (-u) (-w) (-u) (by simp)
    · exact stepH v v v (-v) v (-v) (by simp)
    · exact stepH (-u) u w (-w) u u (by simp)
    · exact stepH u w (-u) u w (-u) (by simp)
    · exact stepH (-u) (-u) (-w) w (-u) u (by simp)
    · exact stepH 0 0 1 (-1) 0 0 (by simp)
    · exact stepH (-w) (-u) (-u) u (-u) w (by simp)
    · exact stepH u u (-w) w u (-u) (by simp)
    · exact stepH (-v) (-v) v (-v) (-v) v (by simp)
    · exact stepH (-w) u u (-u) u w (by simp)

theorem all_orbits (A : Fin 22 → Prop) (stepR : ∀ i, A i → A (permR i))
    (stepD : ∀ i, A i → A (permD i)) (h0 : A 0) (h1 : A 1) (h13 : A 13) : ∀ i, A i :=
  have h17 : A 17 := stepR 0 h0
  have h9 : A 9 := stepR 1 h1
  have h4 : A 4 := stepD 1 h1
  have h5 : A 5 := stepD 13 h13
  have h6 : A 6 := stepR 17 h17
  have h7 : A 7 := stepD 17 h17
  have h2 : A 2 := stepR 9 h9
  have h10 : A 10 := stepD 9 h9
  have h18 : A 18 := stepR 4 h4
  have h20 : A 20 := stepR 5 h5
  have h11 : A 11 := stepD 6 h6
  have h19 : A 19 := stepD 2 h2
  have h14 : A 14 := stepR 10 h10
  have h16 : A 16 := stepR 18 h18
  have h21 : A 21 := stepD 18 h18
  have h8 : A 8 := stepR 20 h20
  have h3 : A 3 := stepR 11 h11
  have h12 : A 12 := stepR 19 h19
  have h15 : A 15 := stepR 14 h14
  fun i => by fin_cases i <;>
    [exact h0; exact h1; exact h2; exact h3; exact h4; exact h5; exact h6; exact h7; exact h8; exact h9; exact h10; exact h11; exact h12; exact h13; exact h14; exact h15; exact h16; exact h17; exact h18; exact h19; exact h20; exact h21]

end T22.Local
