import T22.FaceInsert
noncomputable section
open Finset
open scoped Classical
namespace T22.Drawing.Atlas

variable {T A : Atlas} {n : ℕ} {i j k : Label}

def added (T A : Atlas) (i : Label) := T.nbr i \ A.nbr i
def sectors (A : Atlas) (i : Label) := (A.nbr i).filter fun j => ∃ k, A.Tri i j k

theorem Reverse.nbr (p : T.Reverse A n) (i : Label) : A.nbr i ⊆ T.nbr i :=
  fun _ e => mem_nbr.mpr (p.mono (mem_nbr.mp e))

theorem Reverse.degree_count (p : T.Reverse A n) (i : Label) :
    (T.added A i).card + A.degree i = T.degree i :=
  card_sdiff_add_card_eq_card (p.nbr i)

theorem Reverse.total (p : T.Reverse A n) : ∑ i, (T.added A i).card = 2*n :=
  have hh : (∑ i, (T.added A i).card) + (∑ i, A.degree i) = ∑ i, T.degree i :=
    (sum_add_distrib.symm).trans (sum_congr rfl fun i _ => p.degree_count i)
  by linarith only [hh,p.degree_sum]

theorem Reverse.keep_tri (p : T.Reverse A n) : ∀ {i j k}, A.Tri i j k → T.Tri i j k := by
  induction p with
  | start => exact id
  | erase c _ _ ih => exact fun e => ih (c.keep_tri e)

/-- Each inserted neighbor consumes a distinct nontriangular sector of the
original rotation. The injection sends an inserted dart to its successor. -/
theorem Reverse.bound (p : T.Reverse A n) (h : T.Regular) (ht : T.Pure)
    (ha : A.Regular) (i : Label) :
    (T.added A i).card + (A.sectors i).card ≤ A.degree i :=
  have maps (j : Label) (hj : j ∈ T.added A i) : T.turn j i ∈ A.nbr i \ A.sectors i :=
    have ij := mem_nbr.mp (mem_sdiff.mp hj).1
    have nij : ¬ A.edge i j := fun e => (mem_sdiff.mp hj).2 (mem_nbr.mpr e)
    have ⟨k,t⟩ := ht j i (h.rev ij)
    have ik := p.independent h ij nij t.b.edge (h.rev t.c.edge)
    have out : k ∉ A.sectors i := fun e =>
      have ⟨l,hl⟩ := (mem_filter.mp e).2
      have eq : j = l := t.b.next.symm.trans (p.keep_tri hl).a.next
      nij (eq.symm ▸ ha.rev hl.c.edge)
    t.a.next.symm ▸ mem_sdiff.mpr ⟨mem_nbr.mpr ik,out⟩
  have he : (T.added A i).card ≤ (A.nbr i \ A.sectors i).card :=
    card_le_card_of_injOn (fun j => T.turn j i) maps
      fun _ hx _ hy e => h.inj (h.rev (mem_nbr.mp (mem_sdiff.mp hx).1))
        (h.rev (mem_nbr.mp (mem_sdiff.mp hy).1)) e
  (Nat.add_le_add_right he _).trans (card_sdiff_add_card_eq_card (filter_subset _ _)).le

end T22.Drawing.Atlas
