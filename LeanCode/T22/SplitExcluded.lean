import T22.SplitTieTest
import T22.SplitQuick

/-! The equal-degree pivot test is a strict comparison of the two
neighbor costs. Either the endpoint or the marker rule is enough. -/
noncomputable section
namespace T22.Split.Layers
open T22.Rank.Labels

def Excluded (G : AdjTable) (i : Vertex) := Shortcut G i ∨ EqualEnds G i

variable {H : AdjTable} {u v a b : Vertex} {n q : ℕ}
namespace Contractible
variable (h : Contractible H u v a b)
include h
theorem selected_pair (rule : Pivot (fours (merge H u v)) n H u v) (best : Best H u v) (hn : n < 22) (size : (support (merge H u v)).card = n)
    (e : Same (T22.Rank.Labels.edge q) (merge H u v)) (hq : Prefix n q) : 
    ∃ (i u v : Vertex) (C : Vertex → Bool), i.val < n ∧ ¬Excluded (T22.Rank.Labels.edge q) i ∧
       ActiveCut (T22.Rank.Labels.edge q) i u v C ∧
       ∀ c, CountWitnesses (fours (T22.Rank.Labels.edge q)) n H i (vertex n) (detached (T22.Rank.Labels.edge q) n i u v C c) := by
  obtain ⟨p,fresh,ep⟩ := hq.rename hn e size h.merged_sym merged_deleted
  have c := h.rename p
  have t : T22.Rank.Labels.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have hl : (p.symm u).val < n := by
    rw [← hq.positions hn size ep, p.apply_symm_apply]
    exact mem_support.mpr ⟨a,h.mark_a⟩
  refine ⟨p.symm u,p.symm a,p.symm b,(pull H p) (p.symm v),hl,?_,?_,fun k => ?_⟩
  · exact fun t => t.elim
      (fun e => h.no_shortcut best (by simpa only [p.apply_symm_apply] using (
        e.rename (p := p) (H := merge H u v) ep)))
      (fun e => h.no_tie best (by simpa only [p.apply_symm_apply] using (
        e.rename (p := p) (H := merge H u v) ep)))
  · rw [t]; exact c.active
  · rw [t]

    let r := exchange (p.symm u) (p.symm v) k
    have hr : ∀ i j, detached (merge (pull H p) (p.symm u) (p.symm v)) n
        (p.symm u) (p.symm a) (p.symm b) ((pull H p) (p.symm v)) k i j =
        H (p (r i)) (p (r j)) := c.positions hv k
    have eq : fours (merge (pull H p) (p.symm u) (p.symm v)) = fours (merge H u v) :=
      by rw [←t];exact (T22.Split.counts (σ:=p) (f:=fun i => (hood (T22.Rank.Labels.edge q) i).card)
             (t:=fun i => (hood (merge H u v) i).card) (degree_rename ep)).1
    have rule' := eq.symm ▸ rule
    have ev : vertex n = p.symm v := by rw [← fresh,p.symm_apply_apply]
    refine ⟨⟨⟨r.trans p,hr⟩,Best.move (p := r.trans p) hr ?_⟩,Pivot.move (p:=r.trans p) hr ?_⟩
    all_goals cases k <;> simp only [ev,r,exchange,Equiv.trans_apply,if_false,if_true,
      Bool.false_eq_true,Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.refl_apply,
      p.apply_symm_apply] <;> first | exact best | exact best.swap | exact rule' | exact rule'.swap


end Contractible

def familyHint (q : Graph) (i : Vertex) (w : ℕ) :=
  if Nat.beq (val w 0) 31 then
    tied (parent q) i (vertex (val w 1)) (vertex (val w 2)) (vertex (val w 3))
      (vertex (val w 4)) (vertex (val w 5)) (vertex (val w 6))
  else whole q i w

theorem hint_sound {i : Vertex} {w : ℕ} (hq : layout q = true)
    (h : familyHint q i w = true) : Excluded (edge q) i :=
  if e : Nat.beq (val w 0) 31 = true then
    have hi : tied (parent q) i (vertex (val w 1)) (vertex (val w 2)) (vertex (val w 3))
        (vertex (val w 4)) (vertex (val w 5)) (vertex (val w 6)) = true :=
      by simpa only [familyHint,if_pos e] using h
    .inr ((parent_eq hq) ▸ tied_sound hi)
  else .inl (whole_sound hq (w:=w) (by simpa only [familyHint,if_neg e] using h))

theorem Excluded.active {G : AdjTable} {i : Vertex} (e : Excluded G i) :
    ∃ j, G i j = true :=
  e.elim
    (fun ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ =>
      let ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
      ⟨j,hood_mem.mp hj⟩)
    (fun ⟨_,y,a,_,_,co,_,_,_,_,_,eq,_⟩ =>
      have ha : a ∈ hood G y := hood_mem.mpr co.2.2.1
      let ⟨j,hj⟩ := Finset.card_pos.mp ((Finset.card_pos.mpr ⟨_,ha⟩).trans_eq eq)
      ⟨j,hood_mem.mp hj⟩)

end T22.Split.Layers
