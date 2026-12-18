import T22.FaceSectors

/-! Consequences of an actual completion, including the degree budgets. -/
noncomputable section
open Finset T22.DrawingCounts
open scoped Classical RealInnerProductSpace
namespace T22.Drawing

variable {E F : Type} [Fintype E] {Y : Config} {M : Map E F} {T : Atlas} {d : ℕ}
    {h : Contacts Y M}

structure Sectors (A : Atlas) : Prop where
  six (i : Label) : A.degree i = 6 → 2 ≤ (A.sectors i).card
  seven (i : Label) : A.degree i = 7 → 6 ≤ (A.sectors i).card

theorem Completed.degree_count (r : Completed h T d) (i : Label) :
    (T.added h.atlas i).card + degree Y i = T.degree i :=
  (congrArg (_ + ·) (h.atlas_degree i).symm).trans (r.path.degree_count i)

theorem Completed.degree_range (r : Completed h T d) (ha : h.atlas.Regular)
    (hd : Degrees Y) (sec : Sectors h.atlas) (i : Label) : 4 ≤ T.degree i ∧ T.degree i ≤ 10 :=
  have hh := r.path.bound r.sphere.toRegular r.triangles ha i
  have eq := r.path.degree_count i
  have hi := h.atlas_degree i
  have hs := sec.six i
  have ht := sec.seven i
  have hu := hd.upper i
  ⟨r.sphere.degree i, by omega⟩

theorem Completed.full (r : Completed h T d) (hd : Degrees Y) {i j : Label}
    (e : T.edge i j) (low : T.degree i = 4) : 0.475 ≤ ⟪Y i,Y j⟫ :=
  have eq : h.atlas.nbr i = T.nbr i :=
    eq_of_subset_of_card_le (r.path.nbr i)
      (show T.degree i ≤ h.atlas.degree i from
        low.trans_le ((hd.lower i).trans (h.atlas_degree i).ge))
  have hj : j ∈ h.atlas.nbr i := eq.symm ▸ Atlas.mem_nbr.mpr e
  (mem_neighbors.mp (Atlas.mem_nbr.mp hj)).2

def Atlas.fours (T : Atlas) := (univ.filter (fun i => T.degree i = 4)).card

theorem Completed.budget (r : Completed h T d) (hd : Degrees Y)
    (hc : nDeg Y 4 + nDeg Y 7 ≤ 5) :
    T.fours ≤ 5 ∧ T.fours + T.surplus ≤ 17 :=
  have sub : univ.filter (fun i => T.degree i = 4) ⊆ univ.filter (fun i => degree Y i = 4) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _, le_antisymm
      ((Nat.le_add_left _ _).trans ((r.degree_count i).trans_le (mem_filter.mp hi).2.le)) (hd.lower i)⟩
  have hsum (i : Label) : (if T.degree i = 4 then 1 else 0) + (T.degree i - 6) ≤
      (if degree Y i = 4 then 1 else 0) + (if degree Y i = 7 then 1 else 0) +
        (T.added h.atlas i).card :=
    have he := r.degree_count i
    have h₁ := hd.lower i
    have h₂ := hd.upper i
    by split_ifs <;> omega
  have g : T.fours + T.surplus ≤ nDeg Y 4 + nDeg Y 7 + 2*d := by
    simpa only [sum_add_distrib,sum_boole,Nat.cast_id,Atlas.fours,Atlas.surplus,nDeg,
      r.path.total] using sum_le_sum (s:=univ) (fun i _ => hsum i)
  have hi := r.insertions
  ⟨(card_le_card sub).trans ((Nat.le_add_right _ _).trans hc), by omega⟩

end T22.Drawing
