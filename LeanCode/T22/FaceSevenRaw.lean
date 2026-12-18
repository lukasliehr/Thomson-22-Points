import T22.FaceSeven

/-! The eight spokes give 28 possible pairs, of which eight are
adjacent. The underlying unsigned angles of the adjacent pairs
make exactly one full turn. -/
noncomputable section
namespace T22.Seven
open Rank.Labels Finset Strong
open Rank (Label)
open Rank.TripleSum (gram)
open scoped RealInnerProductSpace

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem spokes_card : spokes.card = 8 := by decide +kernel
theorem links_card : links.card = 28 := by decide +kernel

theorem occurrences : ∀ i : Label, (∑ p ∈ links,
    ((if p.1 = i then 1 else 0 : ℕ) + (if p.2 = i then 1 else 0))) =
    if i ∈ spokes then 7 else 0 := by decide +kernel

theorem links_sum (f : Label → ℝ) :
    (∑ p ∈ links, (f p.1 + f p.2)) = 7 * ∑ i ∈ spokes, f i := by
  let w := fun p : Label × Label => fun i : Label =>
    ((if p.1 = i then 1 else 0 : ℝ) + (if p.2 = i then 1 else 0))
  have eq (p : Label × Label) : f p.1 + f p.2 = ∑ i, w p i * f i :=
    by simp [w,add_mul,sum_add_distrib]
  have hw (i) : (∑ p ∈ links, w p i) = if i ∈ spokes then 7 else 0 := by
    simpa only [w,Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      using congrArg (Nat.cast : ℕ → ℝ) (occurrences i)
  simp only [eq]
  rw [sum_comm]
  simp only [← sum_mul,hw,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]

theorem Mesh.selected {Y : Config} (m : Mesh Y) :
    (∑ p ∈ links, if m.e p.1 p.2 then (1:ℝ) else 0) = 8 := by
  have h := m.incidence (fun _ => 1)
  rw [← sum_mul,sum_const,spokes_card] at h
  norm_num at h ⊢
  linarith only [h]

theorem Ordered.polar {Y : Config} {q : ℕ} {k : Label} {σ : Equiv.Perm Label}
    (o : Ordered q k σ) (s : Census.State Y q) (f : Price.Fan Y q) :
    (∑ p ∈ links, if edge q (σ p.1) (σ p.2) then
      angle (gram (Y ∘ σ) p.1 p.2) (u (Y ∘ σ) p.1) (u (Y ∘ σ) p.2) else 0) =
      2 * Real.pi := by
  have h := o.twice (fun i j => corner Y i j k)
    (fun i j => by simp only [corner,angle,real_inner_comm (Y i) (Y j),mul_comm])
  have t : (∑ i, ∑ j, if face q k i j then corner Y i j k else 0) = 4 * Real.pi := by
    simpa only [cyclic_face q k] using Price.Fan.angle_sum s f k
  rw [t] at h
  have e (p : Label × Label) : corner Y (σ p.1) (σ p.2) k =
      angle (gram (Y ∘ σ) p.1 p.2) (u (Y ∘ σ) p.1) (u (Y ∘ σ) p.2) := by
    simp only [corner,u,gram,Function.comp_apply,o.first,real_inner_comm (Y k) (Y (σ p.1)),
      real_inner_comm (Y k) (Y (σ p.2))]
  simp only [e] at h
  linarith only [h]

end T22.Seven
#print axioms T22.Seven.links_sum
#print axioms T22.Seven.Mesh.selected
