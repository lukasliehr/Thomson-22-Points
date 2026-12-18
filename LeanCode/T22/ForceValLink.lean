import T22.ForceValDomains
import T22.FaceReduction

/-! Degree seven. The extra multiple of the link count adds no positive
charge when at most five pairs among the seven neighbors are contacts. -/
noncomputable section
namespace T22.ForceVal
open Finset Rank.TripleSum DrawingCounts
open Drawing
open scoped RealInnerProductSpace Classical

def chosen (j : I) := kind 7 j = 0
def selected (a : I × I) := a.1 < a.2 ∧ chosen a.1 ∧ chosen a.2
instance (a : I × I) : Decidable (selected a) := by unfold selected chosen; infer_instance

def candidates : Finset (I × I) := univ.filter selected
def links (Y : Config) : Finset (I × I) :=
  candidates.filter (fun a => 0.475 ≤ gram Y a.1 a.2)

theorem chosen_iff {j : I} : chosen j ↔ j ≠ 0 ∧ j.val ≤ 7 := by
  simp only [chosen,kind]
  split_ifs <;> simp_all

theorem card_candidates : candidates.card = 21 := by decide +kernel

theorem pole_region {Y : Config} (ha : admissible Y) (hc : cap Y)
    (ht : ∀ j : I, j ≠ 0 → (j.val ≤ 7 ↔ 0.475 ≤ gram Y 0 j)) : seven.domain Y := by
  intro i j h
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  by_cases hi : i = 0
  · by_cases he : j.val ≤ 7 <;>
      simp only [hi, Data.classes, edge, if_true, if_false,
        show seven.d = 7 by rfl, kind, if_neg hj, he]
    · change (ForceBern.Span.mk 475 795).contains (gram Y 0 j)
      exact ⟨by norm_num; linarith only [(ht _ hj).mp he], (box Y ha hc hj.symm).2⟩
    · change (ForceBern.Span.mk (-1000) 475).contains (gram Y 0 j)
      exact ⟨(box Y ha hc hj.symm).1, by norm_num; linarith only [mt (ht _ hj).mpr he]⟩
  · rw [outside seven hi hj]
    exact box Y ha hc h.ne

def tax (Y : Config) (a : I × I) :=
  (seven.mu:ℝ) / 2^48 * ((if 0.475 ≤ gram Y a.1 a.2 then 1 else 0) - 5/21)

theorem charge_at (Y : Config) (i j k : I) :
    (if i < j ∧ j < k then seven.bonus Y i j k else 0) =
    (if i = 0 then if selected (j,k) then tax Y (j,k) else 0 else 0) :=
  if hi : i = 0 then
    by
      subst i
      by_cases hj : chosen j
      · have hp : (0 : I) < j := lt_of_le_of_ne (Fin.zero_le j) (chosen_iff.mp hj).1.symm
        simp only [Data.bonus,Data.adjust,Data.classes,show seven.d = 7 by rfl,
          kind_zero,hp,true_and,selected,tax,chosen] at *
        simp [hj,ite_and]
      · simp [Data.bonus,Data.adjust,Data.classes,show seven.d = 7 by rfl,
          kind_zero,selected,show kind 7 j ≠ 0 from hj,chosen]
  else by
    simp [Data.bonus,Data.adjust,Data.classes,kind_ne seven.d hi,hi]

theorem taxes (Y : Config) :
    triples (seven.bonus Y) = ∑ a ∈ candidates, tax Y a := by
  simp only [triples,charge_at,candidates,sum_filter,Fintype.sum_prod_type]
  simp only [← ite_sum_zero, sum_ite_eq', mem_univ,if_true]

theorem nonpositive {Y : Config} (h : (links Y).card ≤ 5) :
    triples (seven.bonus Y) ≤ 0 :=
  have h' : ((links Y).card : ℝ) ≤ 5 := by exact_mod_cast h
  have hsum : (∑ a ∈ candidates, if 0.475 ≤ gram Y a.1 a.2 then (1:ℝ) else 0)
      = (links Y).card := by rw [← sum_filter]; simp [links]
  by
    rw [taxes]
    simp only [tax,← mul_sum,sum_sub_distrib,hsum,sum_const,card_candidates,
      nsmul_eq_mul,Nat.cast_ofNat]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

variable {Y : Config} {o : I}

theorem pole_not : o ∉ neighbors Y o := fun h => (mem_neighbors.mp h).1 rfl

theorem ordered_neighbors (hd : degree Y o = 7) (j : I) :
    chosen j ↔ order o (neighbors Y o) j ∈ neighbors Y o :=
  have e : (neighbors Y o).card = 7 := hd
  have h := first_order (pole_not (Y := Y) (o := o)) j
  chosen_iff.trans ⟨fun a =>
    (h.mpr (e.symm ▸ a.2)).resolve_left (fun he => a.1 ((pole_order _ _ _).mp he)),
    fun a => ⟨fun h0 => pole_not (((pole_order _ _ _).mpr h0) ▸ a), e ▸ h.mp (.inr a)⟩⟩

theorem ordered_threshold (hd : degree Y o = 7) (j : I) (hj : j ≠ 0) :
    j.val ≤ 7 ↔ 0.475 ≤ gram (sortY Y o (neighbors Y o)) 0 j :=
  have e : order o (neighbors Y o) 0 = o := (pole_order _ _ _).mpr rfl
  have ne : order o (neighbors Y o) j ≠ o := mt (pole_order _ _ _).mp hj
  have key := (ordered_neighbors hd j).trans mem_neighbors
  by
    rw [chosen_iff, and_iff_right hj, and_iff_right ne] at key
    simpa only [sortY,gram,Function.comp_apply,e] using key

theorem links_mem {W : Config} (a : I × I) (h : a ∈ links W) :
    selected a ∧ 0.475 ≤ gram W a.1 a.2 :=
  ⟨(mem_filter.mp (mem_filter.mp h).1).2, (mem_filter.mp h).2⟩

theorem into_sectors {E F : Type} {M : Map E F} (h : Contacts Y M) (fac : Facial Y M)
    (f : Equiv.Perm I) (A : Finset (I × I)) (o : I)
    (hm : ∀ a ∈ A, a.1 < a.2 ∧ Adj Y o (f a.1) ∧ Adj Y o (f a.2) ∧ Adj Y (f a.1) (f a.2)) :
    A.card ≤ (h.atlas.sectors o).card :=
  let edges := (h.atlas.sectors o).image fun j => ({j,h.atlas.turn o j} : Finset Label)
  have sub (a : I × I) (ha : a ∈ A) : ({f a.1,f a.2} : Finset Label) ∈ edges :=
    have ⟨_,h₁,h₂,hh⟩ := hm a ha
    have put {a b} (t : h.atlas.Tri o a b) : ({a,b} : Finset Label) ∈ edges :=
      mem_image.mpr ⟨a,mem_filter.mpr ⟨Atlas.mem_nbr.mpr t.a.edge,b,t⟩,by rw [t.a.next]⟩
    (fac o _ _ h₁ hh (h.reverse h₂)).elim
      (fun t => put (h.tri t))
      (fun t => by rw [pair_comm]; exact put (h.tri t).rot.rot)
  have uniq {i j : I × I} (hi : i ∈ A) (hj : j ∈ A)
      (e : ({f i.1,f i.2} : Finset Label) = {f j.1,f j.2}) : i = j :=
    have h₁ : f i.1 ∈ ({f j.1,f j.2} : Finset Label) :=
      e ▸ (by simp : f i.1 ∈ ({f i.1,f i.2} : Finset Label))
    have h₂ : f i.2 ∈ ({f j.1,f j.2} : Finset Label) :=
      e ▸ (by simp : f i.2 ∈ ({f i.1,f i.2} : Finset Label))
    by
      simp only [mem_insert,mem_singleton,f.injective.eq_iff] at h₁ h₂
      have a := (hm i hi).1
      have b := (hm j hj).1
      rcases h₁ with e|e <;> rcases h₂ with f|f
      · exact False.elim (a.ne (e.trans f.symm))
      · exact Prod.ext e f
      · exact False.elim (a.asymm (by rw [e,f]; exact b))
      · exact False.elim (a.ne (e.trans f.symm))
  (card_le_card_of_injOn (fun i : I × I => ({f i.1,f i.2} : Finset Label)) sub
    (fun _ hi _ hj eq => uniq hi hj eq)).trans card_image_le

theorem to_sectors {E F : Type} {M : Map E F} (h : Contacts Y M) (fac : Facial Y M)
    (hd : degree Y o = 7) :
    (links (sortY Y o (neighbors Y o))).card ≤ (h.atlas.sectors o).card :=
  let f := order o (neighbors Y o)
  into_sectors h fac f _ o fun a ha =>
    have ⟨e,t⟩ := links_mem a ha
    ⟨e.1, (ordered_neighbors hd _).mp e.2.1, (ordered_neighbors hd _).mp e.2.2,
     mem_neighbors.mpr ⟨f.injective.ne e.1.ne.symm,t⟩⟩

end T22.ForceVal
