import T22.FaceSevenAngle
import T22.MomentDomain

/-! An actual valence-eight vertex, placed first and followed by its
eight mesh neighbors, gives the eight-spoke comparison domain. -/
noncomputable section
namespace T22.Seven
open Rank.Labels Finset Strong
open Rank (Label)
open Rank.TripleSum (gram)
open scoped RealInnerProductSpace

open Price.Chart
variable {Y : Config} {q : ℕ} {k i j : Label} {σ : Equiv.Perm Label}

theorem charged (s : Census.State Y q) (k : Label) (f : Label → ℝ) :
    (∑ i, ∑ j, if face q k i j then f i else 0) =
      2 * (∑ i, if edge q k i then f i else 0) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : edge q k i = true
  · rw [← sum_filter,sum_const,nsmul_eq_mul,common_faces s.toValidCounts k i e,if_pos e]
    norm_num
  simp [face,e]

theorem clipped (s : Census.State Y q) (c : Price.Compatible Y q)
    (ij : edge q i j = true) (ik : edge q i k = true) (jk : edge q j k = true)
    (w : gram Y i j < 0.475) :
    gram Y i j ∈ box true false ∧ gram Y i k ∈ box false true ∧ gram Y j k ∈ box false true :=
  have rev : ⟪Y j,Y i⟫ < 0.475 := (real_inner_comm _ _).trans_lt w
  ⟨⟨s.edgeLo _ _ ij,w.le⟩,
   ⟨Moment.Interval.triangle_rim s c.gaps ij ik jk w,s.cap i k (Price.different ik)⟩,
   ⟨Moment.Interval.triangle_rim s c.gaps ((Rank.edge_swap _ _ _).trans ij) jk ik rev,
      s.cap j k (Price.different jk)⟩⟩

theorem region (s : Census.State Y q) (c : Price.Compatible Y q)
    (ki : edge q k i = true) (kj : edge q k j = true) (ij : edge q i j = true) :
    Region (gram Y k i) (gram Y k j) (gram Y i j) := by
  unfold Region
  split
  · exact clipped s c ki kj ij ‹_›
  split
  · rename_i e
    have r := clipped s c kj ki ((Rank.edge_swap _ _ _).trans ij) e
    simpa only [gram,real_inner_comm (Y i) (Y j)] using r
  split
  · rename_i e
    have r := clipped s c ij ((Rank.edge_swap _ _ _).trans ki) ((Rank.edge_swap _ _ _).trans kj) e
    simpa only [gram,real_inner_comm (Y k) (Y i),real_inner_comm (Y k) (Y j)] using r
  · rename_i a b d
    exact ⟨⟨le_of_not_gt d,s.cap _ _ (Price.different ij)⟩,
      ⟨le_of_not_gt a,s.cap _ _ (Price.different ki)⟩,
      ⟨le_of_not_gt b,s.cap _ _ (Price.different kj)⟩⟩

theorem other (s : Census.State Y q) (ne : i ≠ j) (e : edge q i j = false) :
    gram Y i j ≤ 0.475 := le_of_not_gt fun h => Bool.false_ne_true (e.symm.trans (s.includes _ _ ne h.le))

namespace Ordered
variable (o : Ordered q k σ)
include o

theorem incidence (s : Census.State Y q) (f : Label → ℝ) :
    (∑ p ∈ links, (if edge q (σ p.1) (σ p.2) then 1 else 0:ℝ) *
      (f p.1 + f p.2)) = 2 * ∑ i ∈ spokes, f i := by
  let g := fun i => f (σ.symm i)
  have e : (∑ i, if edge q k i then g i else 0) = ∑ i ∈ spokes, f i := by
    rw [← Equiv.sum_comp σ (fun i => if edge q k i then g i else 0)]
    simp only [o.inside,g,σ.symm_apply_apply,← sum_filter,filter_mem_eq_inter,univ_inter]
  have t := o.twice (fun i j => g i + g j) (fun i j => add_comm _ _)
  have a := (charged s k g).trans (congrArg (2*·) e)
  have b : (∑ i, ∑ j, if face q k i j then g j else 0) = 2 * ∑ i ∈ spokes, f i := by
    rw [sum_comm]
    simpa only [Strong.Polar.face_flip q k] using a
  have hg (i j) : (if face q k i j then g i + g j else 0) =
      (if face q k i j then g i else 0) + (if face q k i j then g j else 0) := by split <;> simp
  simp only [hg,sum_add_distrib,a,b] at t
  simp only [g,σ.symm_apply_apply] at t
  simp only [ite_mul,one_mul,zero_mul]
  linarith only [t]

theorem get (s : Census.State Y q) (c : Price.Compatible Y q) (f : Price.Fan Y q) :
    Nonempty (Mesh (Y ∘ σ)) := by
  refine ⟨⟨fun i j => edge q (σ i) (σ j),?_,?_,?_,?_,o.incidence s,o.total s f⟩⟩
  · intro i ne hi
    have he := (o.inside i).mpr (mem_spokes.mpr ⟨ne,hi⟩)
    simp only [u,gram,Function.comp_apply,o.first]
    exact le_trans (by norm_num) (s.edgeLo _ _ he)
  · intro i hi
    have he : edge q k (σ i) = false := Bool.eq_false_iff.mpr
      fun t => hi.not_ge (mem_spokes.mp ((o.inside i).mp t)).2
    have ne : k ≠ σ i := by rw [← o.first];exact σ.injective.ne ((show (0:Label) < i from Fin.lt_def.mpr (lt_trans (by decide : 0 < 8) hi)).ne)
    simp only [u,gram,Function.comp_apply,o.first]
    exact other s ne he
  · intro i j t e
    obtain ⟨_,a,b⟩ := mem_links.mp t
    simp only [u,gram,Function.comp_apply,o.first]
    exact region s c ((o.inside _).mpr a) ((o.inside _).mpr b) e
  · intro i j t e
    exact other (Y:=Y) s (σ.injective.ne (mem_links.mp t).1.ne) e

end Ordered

theorem mesh_of_degree8 (s : Census.State Y q) (c : Price.Compatible Y q) (f : Price.Fan Y q)
    (k : Label) (d : Rank.degree q k = 8) :
    ∃ σ : Equiv.Perm Label, Nonempty (Mesh (Y ∘ σ)) :=
  let ⟨σ,t⟩ := order d
  ⟨σ,t.get s c f⟩

end T22.Seven
#print axioms T22.Seven.mesh_of_degree8
