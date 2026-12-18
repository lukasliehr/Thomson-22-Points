import T22.ParamSeven
import T22.PriceDelaunay
import T22.ForceCrossForce

/-! Reindex the eight neighbors. A sum over increasing neighbor pairs
is half a directed sum around the original pole. -/
noncomputable section
namespace T22.Seven
open Rank.Labels Finset Strong
open Rank (Label)
open Rank.TripleSum (gram)
open scoped RealInnerProductSpace

variable {Y : Config} {q : ℕ} {k i j : Label} {σ : Equiv.Perm Label}

theorem mem_spokes : i ∈ spokes ↔ i ≠ 0 ∧ i.val ≤ 8 :=
  by simp [spokes]

theorem mem_links : (i,j) ∈ links ↔ i < j ∧ i ∈ spokes ∧ j ∈ spokes := by
  simp only [links,mem_filter,mem_univ,true_and,mem_spokes]
  exact ⟨fun ⟨lt,ne,b⟩ => ⟨lt,⟨ne,(Fin.lt_def.mp lt).le.trans b⟩,
    (show (0 : Label) < j by exact Fin.lt_def.mpr (lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp lt))).ne',b⟩,
    fun e => ⟨e.1,e.2.1.1,e.2.2.2⟩⟩

structure Ordered (q : ℕ) (k : Label) (σ : Equiv.Perm Label) : Prop where
  first : σ 0 = k
  inside (i : Label) : edge q k (σ i) = true ↔ i ∈ spokes

theorem order (h : Rank.degree q k = 8) : ∃ σ, Ordered q k σ := by
  let N := Rank.neighbors q k
  have he : spokes.card = N.card :=
    (show spokes.card = 8 by decide +kernel).trans ((Price.degree_card q k).trans h).symm
  let e : ↥spokes ≃ ↥N := Fintype.equivOfCardEq (by simpa using he)
  let a : Option ↥spokes → Label
    | none => 0
    | some i => i
  let b : Option ↥spokes → Label
    | none => k
    | some i => e i
  have ak (i : ↥spokes) : i.val ≠ 0 := (mem_spokes.mp i.property).1
  have bk (i : ↥spokes) : k ≠ (e i).val := Price.different ((Price.neighbor _ _ _).mp (e i).property)
  have ha : Function.Injective a := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact ((ak _) h.symm).elim
    · exact ((ak _) h).elim
    · exact congrArg some (Subtype.ext h)
  have hb : Function.Injective b := by
    intro i j h
    cases i <;> cases j
    · rfl
    · exact ((bk _) h).elim
    · exact ((bk _) h.symm).elim
    · exact congrArg some (e.injective (Subtype.ext h))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  have eq (i : ↥spokes) : p i = (e i).val := hp (some i)
  refine ⟨p,hp none,fun i => ?_⟩
  rw [← Price.neighbor]
  constructor
  · intro hi
    let j := e.symm (⟨p i,hi⟩ : ↥N)
    have t : p j = p i := (eq j).trans (congrArg Subtype.val (e.apply_symm_apply _))
    exact p.injective t ▸ j.property
  · intro hi
    have t := eq ⟨i,hi⟩
    exact t.symm ▸ (e ⟨i,hi⟩).property

namespace Ordered
variable (o : Ordered q k σ)
include o

theorem face_iff : face q k (σ i) (σ j) = true ↔
    i ∈ spokes ∧ j ∈ spokes ∧ edge q (σ i) (σ j) = true :=
  by simp only [face,Bool.and_eq_true,o.inside,and_assoc]

theorem twice (F : Label → Label → ℝ) (hs : ∀ i j, F i j = F j i) :
    2 * (∑ p ∈ links, if edge q (σ p.1) (σ p.2) then F (σ p.1) (σ p.2) else 0) =
      ∑ i, ∑ j, if face q k i j then F i j else 0 := by
  let H := fun i j => if face q k i j then F i j else 0
  let G := fun i j => H (σ i) (σ j)
  have sym (i j) : G i j = G j i := by
    simp only [G,H,Strong.Polar.face_flip q k (σ i) (σ j),hs (σ i) (σ j)]
  have diag (i) : G i i = 0 := by simp [G,H,face,Rank.edge_diag]
  have outer : (∑ i, ∑ j, G i j) = ∑ i, ∑ j, H i j := by
    simp only [G,Equiv.sum_comp σ]
    exact Equiv.sum_comp σ (fun i => ∑ j, H i j)
  have he := Rank.split_sum G sym
  simp only [diag,sum_const_zero,zero_add] at he
  rw [show (∑ i, ∑ j, if face q k i j then F i j else 0) = 2*Rank.pairs G from outer.symm.trans he]
  congr 1
  rw [Rank.pairs,show links = (univ : Finset (Label × Label)).filter
      (fun p => p.1 < p.2 ∧ p.1 ∈ spokes ∧ p.2 ∈ spokes) from by
        ext ⟨i,j⟩;rw [mem_links,mem_filter];simp]
  rw [sum_filter,← univ_product_univ,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [G,H,o.face_iff]
  split_ifs <;> simp_all only <;> tauto

end Ordered
end T22.Seven
