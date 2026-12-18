import T22.SplitSelect

/-! Priority-aware version of the split reduction. Endpoint exchanges
and link reversals preserve the priority of the contraction. -/
noncomputable section
open T22.Drawing Finset T22.Rank.Labels CAP.Enum
open scoped Classical
namespace T22.Split.Layers

variable {q : Graph} {n d : ℕ} {i u v : Vertex} {p : Equiv.Perm Vertex}
variable {C : Vertex → Bool} {R : Ring} {H : AdjTable}
theorem preserve_order (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val)
    (cut : ActiveCut (edge q) i u v C) (lt : (p.symm u).val < (p.symm v).val)
    (graphs : ∀ c, Witnesses H i (vertex n) (detached (edge q) n i u v C c)) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ Witnesses H i (vertex n) (newEdge q n i R s r) := by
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

theorem preserve_cut (link : Link (edge q) i d p)
    (inv : ∀ j, pos R j = (p.symm j).val) (cut : ActiveCut (edge q) i u v C)
    (graphs : ∀ c, Witnesses H i (vertex n) (detached (edge q) n i u v C c)) :
    ∃ s r, s+2 ≤ r ∧ r < d ∧ ¬(s=0 ∧ r+1=d) ∧ Witnesses H i (vertex n) (newEdge q n i R s r) := by
  have ne : (p.symm u).val ≠ (p.symm v).val := fun e => cut.2.2.1 (p.symm.injective (Fin.ext e))
  rcases lt_or_gt_of_ne ne with f|f
  · exact preserve_order link inv cut f graphs
  · exact preserve_order link inv (cut.swap (edge_sym q)) f
      (fun c => by rw [detached_swap]; exact graphs c)


theorem pick_selected {rs : List Ring} {i : Vertex} {R : Ring} {u v : Vertex} {C : Vertex → Bool}
    (hn : n < 22) (ok : allRings q n rs (fun _ _ => true) = true)
    (hr : checkLink q n i R = true) (cut : ActiveCut (edge q) i u v C)
    (graphs : ∀ c, Witnesses H i (vertex n) (detached (edge q) n i u v C c)) :
    ∃ s r, s+2 ≤ r ∧ r < R.d ∧ ¬(s=0 ∧ r+1=R.d) ∧ Witnesses H i (vertex n) (newEdge q n i R s r) :=
  have hc := (links_ok hn (Decode.sound (Bool.and_eq_true_iff.mp ok).1) hr).1
  have a := (Bool.and_eq_true_iff.mp hc).1
  have t := (Bool.and_eq_true_iff.mp a).1
  have hcard := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp t).2
  let p := R.order.perm (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
  have link : Link (edge q) i R.d p :=
    ⟨hcard.trans hn, fun j => (congrArg (· = true)
      (eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp a).2 j))).to_iff.trans Nat.blt_eq.to_iff,
      (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp hc).2⟩
  preserve_cut (R := R) link (fun _ => rfl) cut graphs

end T22.Split.Layers
