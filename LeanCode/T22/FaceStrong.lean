import T22.FaceWeak

/-! A nonedge in the all-contact branch cannot reach the lower threshold.
The contradiction already occurs in the two triangles on one contact. -/
noncomputable section
namespace T22.Census.State
open Finset Rank Rank.Labels T22.FaceDraw.Weak
open scoped RealInnerProductSpace

variable {Y : Config} {q : ℕ} {i j : Label}

theorem degree_two (h : State Y q) (e : edge q i j = true) :
    (neighbors q i ∩ neighbors q j).card = 2 :=
  (common_card _ _ _).trans ((lt_or_gt_of_ne (Price.different e)).elim
    (fun ij => h.adj i j ij e)
    fun ji => (common_swap _ _ _).trans (h.adj j i ji ((edge_swap _ _ _).trans e)))

theorem exists_shared (h : State Y q) (ij : Near Y i j) (he : edge q i j = false) :
    ∃ k, edge q i k = true ∧ edge q j k = true :=
  have hn : common q i j ≠ 0 := fun e =>
    have h₁ : ⟪Y i,Y j⟫ ≤ 0.115 :=
      (lt_or_gt_of_ne ij.1).elim (fun hij => h.gapZero i j hij he e)
        (fun hji => (real_inner_comm _ _).trans_le (h.gapZero j i hji ((edge_swap _ _ _).trans he)
          ((common_swap _ _ _).trans e)))
    by linarith only [ij.2,h₁]
  have ⟨k,hk⟩ := card_pos.mp ((Nat.pos_of_ne_zero hn).trans_eq (common_card q i j).symm)
  have v := mem_inter.mp hk
  ⟨k,(Price.neighbor _ _ _).mp v.1,(Price.neighbor _ _ _).mp v.2⟩

theorem nonedge_strict (h : State Y q) (full : Full Y q) (nc : Drawing.NoCross Y 0.470)
    (ne : i ≠ j) (he : edge q i j = false) : ⟪Y i,Y j⟫ < 0.470 :=
  lt_of_not_ge fun le =>
    have near : Near Y i j := ⟨ne,le⟩
    have fromEdge (a b) (e : edge q a b = true) : Near Y a b :=
      ⟨Price.different e,le_trans (by norm_num) (full a b e)⟩
    have ⟨k,hik,hjk⟩ := h.exists_shared near he
    let S := neighbors q i ∩ neighbors q k
    have jm : j ∉ S := fun h' =>
      Bool.false_ne_true (he.symm.trans ((Price.neighbor _ _ _).mp (mem_inter.mp h').1))
    have both (a) (ha : a ∈ insert j S) : Near Y i a ∧ Near Y k a :=
      (mem_insert.mp ha).elim
        (fun e => e.symm ▸ And.intro near (fromEdge _ _ hjk).rev)
        fun hu =>
          have t := mem_inter.mp hu
          ⟨fromEdge _ _ ((Price.neighbor _ _ _).mp t.1),
           fromEdge _ _ ((Price.neighbor _ _ _).mp t.2)⟩
    have hl := bound_from_sign (insert j S) (fun m => FaceDraw.vol (Y m) (Y i) (Y k))
      fun a ha b hb ab =>
        opposite h nc (fromEdge _ _ hik) (both _ ha).1 (both _ ha).2 (both _ hb).1 (both _ hb).2 ab
    have hm : S.card = 2 := h.degree_two hik
    by rw [card_insert_of_notMem jm,hm] at hl; omega

theorem nonedges (h : State Y q) (full : Full Y q) (nc : Drawing.NoCross Y 0.470) :
    Packed.Bern.Nonedges Y q :=
  fun _ _ ne e => (h.nonedge_strict full nc ne e).le

end T22.Census.State
