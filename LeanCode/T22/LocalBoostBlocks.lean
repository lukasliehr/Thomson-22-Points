import T22.LocalBoostForm
import T22.LocalProcrustes

/-! Convert the natural 66-coordinate quadratic form to 3 by 3 blocks. -/
namespace T22.Boost
open scoped RealInnerProductSpace
open Finset Matrix
noncomputable section

/-- Stack the three Euclidean coordinates of each displacement consecutively. -/
def stack (d : Config) (r : Fin 66) := d (unstack r).1 (unstack r).2

def blockForm (A : Fin 3 → Fin 3 → ℝ) (x y : V) : ℝ :=
  ∑ k, ∑ l, x k * (A k l * y l)

theorem block_add (A B : Fin 3 → Fin 3 → ℝ) (x y : V) :
    blockForm (fun k l => A k l + B k l) x y = blockForm A x y + blockForm B x y := by
  simp only [blockForm, add_mul, mul_add, sum_add_distrib]

theorem block_sub (A B : Fin 3 → Fin 3 → ℝ) (x y : V) :
    blockForm (fun k l => A k l - B k l) x y = blockForm A x y - blockForm B x y := by
  simp only [blockForm, sub_mul, mul_sub, sum_sub_distrib]

theorem block_sum (A : Label → Fin 3 → Fin 3 → ℝ) (x y : V) :
    blockForm (fun k l => ∑ t, A t k l) x y = ∑ t, blockForm (A t) x y :=
  let f := fun k l t => x k * (A t k l * y l)
  calc
    _ = ∑ k, ∑ l, ∑ t, f k l t := by simp only [blockForm, f, sum_mul, mul_sum]
    _ = ∑ k, ∑ t, ∑ l, f k l t := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem block_diag (a : ℝ) (x y : V) :
    blockForm (fun k l => if k = l then a else 0) x y = a * ⟪x,y⟫ := by
  simp only [blockForm, ite_mul, mul_ite, zero_mul, sum_ite_eq, mem_univ,
    if_true, PiLp.inner_apply, Real.inner_apply, mul_sum, mul_comm, mul_left_comm]

theorem block_outer (a : ℝ) (u v x y : V) :
    blockForm (fun k l => a * u k * v l) x y = a * ⟪u,x⟫ * ⟪v,y⟫ :=
  let he : ∀ z w : V, ⟪z,w⟫ = ∑ k, z k * w k := fun z w => by
    simp [PiLp.inner_apply, mul_comm]
  calc
    _ = ∑ k, ∑ l, (a * (u k * x k)) * (v l * y l) :=
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    _ = _ := by rw [he, he, mul_sum _ _ a, sum_mul_sum]

theorem unstack_sum (f : Label → Fin 3 → ℝ) :
    ∑ r, f (unstack r).1 (unstack r).2 = ∑ i, ∑ k, f i k :=
  let g := fun w : Label × Fin 3 => f w.1 w.2
  (Equiv.sum_comp unstack g).trans (Fintype.sum_prod_type g)

theorem stack_norm (d : Config) :
    stack d ⬝ᵥ stack d = ∑ i, ‖d i‖^2 :=
  calc
    _ = ∑ i, ∑ k, d i k * d i k := unstack_sum (fun i k => d i k * d i k)
    _ = _ := sum_congr rfl fun i _ => by
      simpa only [PiLp.inner_apply, Real.inner_apply] using real_inner_self_eq_norm_sq (d i)

theorem stack_form (b : Bool) (X d : Config) :
    stack d ⬝ᵥ H b X *ᵥ stack d =
      ∑ i, ∑ j, blockForm (fun k l => entry b X i k j l) (d i) (d j) :=
  let f := fun i k j l => d i k * (entry b X i k j l * d j l)
  calc
    _ = ∑ r, ∑ c, f (unstack r).1 (unstack r).2 (unstack c).1 (unstack c).2 :=
      sum_congr rfl fun _ _ => mul_sum _ _ _
    _ = ∑ r, ∑ j, ∑ l, f (unstack r).1 (unstack r).2 j l :=
      sum_congr rfl fun r _ => unstack_sum (f (unstack r).1 (unstack r).2)
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f i k j l := unstack_sum (fun i k => ∑ j, ∑ l, f i k j l)
    _ = _ := sum_congr rfl fun _ _ => sum_comm

end
end T22.Boost

