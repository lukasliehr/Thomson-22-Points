import T22.FacePivotRule

/-! Bind the count gate to a simultaneous relabeling of the two pivots,
the two markers and all other vertices. -/
noncomputable section
namespace T22.Split.Layers
open CAP.Enum T22.Rank.Labels Finset

variable {H : AdjTable} {u v a b : Vertex} {n q : ℕ}
def CountWitnesses (count n : ℕ) (H : AdjTable) (x y : Vertex) (F : AdjTable) :=
  Witnesses H x y F ∧ Pivot count n F x y

namespace Contractible
variable (h : Contractible H u v a b)
include h
theorem selected_pivot (rule : Pivot (fours (merge H u v)) n H u v) (best : Best H u v) (hn : n < 22) (size : (support (merge H u v)).card = n)
    (e : Same (T22.Rank.Labels.edge q) (merge H u v)) (hq : Prefix n q) : 
    ∃ (i u v : Vertex) (C : Vertex → Bool), i.val < n ∧ ¬Shortcut (T22.Rank.Labels.edge q) i ∧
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
  · exact fun t => h.no_shortcut best (by simpa only [p.apply_symm_apply] using t.rename (p := p) (H := merge H u v) ep)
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

variable {q : Graph} {n d : ℕ} {i u v : Vertex} {p : Equiv.Perm Vertex}
variable {C : Vertex → Bool} {R : Ring} {H : AdjTable}
theorem pivot_order (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val)
    (cut : ActiveCut (edge q) i u v C) (lt : (p.symm u).val < (p.symm v).val)
    (graphs : ∀ c, CountWitnesses (fours (edge q)) n H i (vertex n) (detached (edge q) n i u v C c)) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ CountWitnesses (fours (edge q)) n H i (vertex n) (newEdge q n i R s r) := by
  obtain ⟨le,ltd,non,bit,hb⟩ := choice_in_order (edge_sym q) link cut lt
  let s := (p.symm u).val
  let r := (p.symm v).val
  have sr : s < r := lt
  have ord (j : Vertex) : edge q i j = true ↔ pos R j < d := by
    rw [inv]; simpa using link.nbr (p.symm j)
  have js (j) : pos R j = s ↔ j = u := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have jr (j) : pos R j = r ↔ j = v := by
    rw [inv]; exact ⟨fun e => p.symm.injective (Fin.ext e),fun e => by rw [e]⟩
  have inside (j : Vertex) : (Nat.blt s (pos R j) && Nat.blt (pos R j) r) =
      innerArc (edge q) i u v C bit j := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Nat.blt_eq,innerArc,bne_iff_ne]
    have e (a : edge q i j = true) (ju : j ≠ u) (jv : j ≠ v) :
        s < pos R j ∧ pos R j < r ↔ (C j == bit) = true := by
      rw [← hb j ⟨a,ju,jv⟩,inv]
      simp [s,r,between,Nat.blt_eq]
    constructor
    · intro m
      have a := (ord j).mpr (m.2.trans ltd)
      have ju := mt (js j).mpr m.1.ne'
      have jv := mt (jr j).mpr m.2.ne
      exact ⟨⟨⟨a,ju⟩,jv⟩,(e a ju jv).mp m⟩
    · rintro ⟨⟨⟨a,ju⟩,jv⟩,he⟩
      exact (e a ju jv).mpr he

  have near (j : Vertex) : ((j == i) || (Nat.ble s (pos R j) && Nat.ble (pos R j) r)) =
      ((j == i) || (j == u) || (j == v) || innerArc (edge q) i u v C bit j) := by
    rw [← inside]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq,Nat.ble_eq,
      ← js j,← jr j]
    by_cases e : j = i <;> simp [e]; omega
  refine ⟨s,r,le,ltd,non,?_⟩
  have eq : newEdge q n i R s r = detached (edge q) n i u v C bit := by
    funext a b
    simp only [newEdge,detached,near,inside]
  rw [eq]
  exact graphs bit

theorem pivot_cut (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val) (cut : ActiveCut (edge q) i u v C)
    (graphs : ∀ c, CountWitnesses (fours (edge q)) n H i (vertex n) (detached (edge q) n i u v C c)) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ CountWitnesses (fours (edge q)) n H i (vertex n) (newEdge q n i R s r) := by
  have ne : (p.symm u).val ≠ (p.symm v).val := fun e => cut.2.2.1 (p.symm.injective (Fin.ext e))
  rcases lt_or_gt_of_ne ne with f|f
  · exact pivot_order link inv cut f graphs
  · exact pivot_order link inv (cut.swap (edge_sym q)) f
      (fun c => by rw [detached_swap]; exact graphs c)


variable {i : Vertex}
variable {R : Ring}
theorem pivot_choice {C : Vertex → Bool} (hn : n < 22)
    (cut : ActiveCut (T22.Rank.Labels.edge q) i u v C)
    (graphs : ∀ c, CountWitnesses (fours (T22.Rank.Labels.edge q)) n H i (vertex n) (detached (T22.Rank.Labels.edge q) n i u v C c))
    (hc : cycles q n i R = true) :
    ∃ s r, s+2 ≤ r ∧ r < R.d ∧ ¬(s=0 ∧ r+1=R.d) ∧ CountWitnesses (fours (T22.Rank.Labels.edge q)) n H i (vertex n) (newEdge q n i R s r) :=
  have a := (Bool.and_eq_true_iff.mp hc).1
  have t := (Bool.and_eq_true_iff.mp a).1
  have hcard := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp t).2
  let p := R.order.perm (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
  have link : Link (T22.Rank.Labels.edge q) i R.d p :=
    ⟨hcard.trans hn, fun j => (congrArg (· = true)
      (eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp a).2 j))).to_iff.trans Nat.blt_eq.to_iff,
      (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp hc).2⟩
  pivot_cut (R := R) link (fun _ => rfl) cut graphs


end T22.Split.Layers
