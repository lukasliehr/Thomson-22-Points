import T22.LocalGenerators
import T22.LocalMeridian

/-! Stationarity of the 22-point family at a critical parameter.

The tangent force at each fixed orbit representative vanishes by invariance.
At label one its direction determines the speed of a straight line in
parameter space. Equivariance then identifies every velocity along this line
with its row force. The first variation is a sum of squared norms. -/
noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace
open Finset Filter

theorem rowForce_equivariant {Q : V ≃ₗᵢ[ℝ] V} {σ : Equiv.Perm (Fin 22)}
    {X : Config} (h : ∀ i, Q (X i) = X (σ i)) (i : Fin 22) :
    Q (rowForce X i) = rowForce X (σ i) :=
  let he : ∀ x y, Q (forceTerm x y) = forceTerm (Q x) (Q y) := fun x y => by
    rw [forceTerm, forceTerm, map_smul, map_sub, map_smul, Q.inner_map_map,
      ← map_sub Q x y, Q.norm_map]
  calc
    _ = ∑ j, Q (forceTerm (X i) (X j)) := map_sum Q _ _
    _ = ∑ j, forceTerm (X (σ i)) (X (σ j)) :=
      sum_congr rfl fun j _ => by rw [he, h, h]
    _ = _ := Equiv.sum_comp σ (fun j => forceTerm (X (σ i)) (X j))

def direction (s : ℝ) := rowForce (P s)

def path (s t : ℝ) := P (line s (direction s 1) t)

theorem path_zero (s : ℝ) : path s 0 = P s := by rw [path, line_zero]

def Velocity (s : ℝ) (i : Fin 22) : Prop :=
  HasDerivAt (fun t => path s t i) (direction s i) 0

theorem velocity_map {Q : V ≃ₗᵢ[ℝ] V} {σ : Equiv.Perm (Fin 22)}
    (h : ∀ a i, Q (P a i) = P a (σ i)) (s : ℝ) (i : Fin 22)
    (hd : Velocity s i) : Velocity s (σ i) :=
  let e : Q (direction s i) = direction s (σ i) := rowForce_equivariant (h s) i
  let he : ∀ t, Q (path s t i) = path s t (σ i) := fun _ => h _ _
  let hf : HasDerivAt (fun t => Q (path s t i)) (Q (direction s i)) 0 :=
    deriv_map (g := fun t => path s t i) hd Q.toContinuousLinearEquiv.toContinuousLinearMap
  (hf.congr_deriv e).congr_of_eventuallyEq (Eventually.of_forall (fun t => (he t).symm))

private theorem velocity_axis {s : ℝ} (ha : admissible (P s)) : Velocity s 0 :=
  let x := direction s 0
  have he : D x = x := rowForce_equivariant (D_P s) 0
  have h1 : -(x 1) = x 1 := congrArg (fun y : V => y 1) he
  have h2 : -(x 2) = x 2 := congrArg (fun y : V => y 2) he
  have ht : ⟪(!₂[1,0,0]:V),x⟫ = 0 := rowForce_tangent ha 0
  have hx : x 0 = 0 := by simpa [PiLp.inner_apply, Fin.sum_univ_three] using ht
  have hy : x 1 = 0 := by linarith only [h1]
  have hz : x 2 = 0 := by linarith only [h2]
  have hv : x = 0 := PiLp.ext fun k => by fin_cases k <;> [exact hx; exact hy; exact hz]
  (hasDerivAt_const (0:ℝ) (!₂[1,0,0] : V)).congr_deriv hv.symm

private theorem velocity_tetra {s : ℝ} (ha : admissible (P s)) : Velocity s 13 :=
  let x := direction s 13
  let v := (Real.sqrt 3)⁻¹
  have he : R x = x := rowForce_equivariant (R_P s) 13
  have h1 : x 1 = x 0 := congrArg (fun y : V => y 0) he
  have h2 : x 2 = x 1 := congrArg (fun y : V => y 1) he
  have ht : ⟪(!₂[v,v,v]:V),x⟫ = 0 := rowForce_tangent ha 13
  have h3 : x 0 * v + x 1 * v + x 2 * v = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_three, mul_comm] using ht
  have hn : v ≠ 0 := by dsimp [v]; positivity
  have hx : x 0 = 0 := mul_right_cancel₀ hn (by rw [h2,h1] at h3; linarith only [h3])
  have hy : x 1 = 0 := h1.trans hx
  have hz : x 2 = 0 := h2.trans hy
  have hv : x = 0 := PiLp.ext fun k => by fin_cases k <;> [exact hx; exact hy; exact hz]
  (hasDerivAt_const (0:ℝ) (!₂[v,v,v] : V)).congr_deriv hv.symm

private theorem velocity_small {s : ℝ} (ha : admissible (P s)) : Velocity s 1 :=
  have he : H (direction s 1) = direction s 1 := rowForce_equivariant (H_P s) 1
  have h0 : -(direction s 1 2) = direction s 1 0 := congrArg (fun y : V => y 0) he
  velocity_repr h0 (rowForce_tangent ha 1)

theorem stationary_P {s : ℝ} (hs : critical s) (ha : admissible (P s)) :
    Stationary (P s) :=
  have hd := all_orbits (Velocity s) (velocity_map R_P s) (velocity_map D_P s)
    (velocity_axis ha) (velocity_small ha) (velocity_tetra ha)
  have ht : ∀ i, ⟪path s 0 i, direction s i⟫ = 0 := fun i => by
    simpa only [path_zero, direction] using rowForce_tangent ha i
  have he := hasDerivAt_energy (Z := path s) (s := 0) (D := direction s)
    ((path_zero s).symm ▸ ha) hd ht
  have hc : HasDerivAt (fun t => energy (path s t)) 0 0 :=
    (hs.2.comp_of_eq 0 (deriv_line s (direction s 1)) (line_zero _ _).symm).congr_deriv (zero_mul _)
  have hz : ∑ i, ⟪direction s i, direction s i⟫ = 0 := by
    simpa only [path_zero, direction] using he.unique hc
  fun i => inner_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => real_inner_self_nonneg)).mp hz i (mem_univ i))

end T22.Local
