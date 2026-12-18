import T22.PriceChartReuseCore

/-! The two recorded opposite vertices exhaust every edge link. The
sorted loop visits the same face once, with all its distinct markings. -/
noncomputable section
namespace T22.Price.Chart.Batch.Reuse
open CAP CAP.Enum Rank.Labels Strong Finset
open Tri (Weight Vec)
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

variable {q : ℕ} {d : Detail} {i j k : Vertex}

theorem pair (e : allPairs (rig q d) = true) (lt : i < j) (he : edge q i j = true) :
    Fast.hits q i j = 2 ∧ here q d i j (d.input.atFst i j) = true ∧
      here q d i j (d.input.atSnd i j) = true :=
  have ht := allPairs_sound e i j
  have hp : (Nat.blt i.val j.val && edge q i j) = true :=
    Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr lt,he⟩
  by rw [rig,if_pos hp] at ht
     simpa only [Bool.and_eq_true,Nat.beq_eq,and_assoc] using ht

theorem mark_all (p : Nonedge.Input.valid q d.input = true)
    (t : allPairs (rig q d) = true) : Fast.Marked q d :=
  fun i j lt e =>
    let ⟨le,ha,hb,_⟩ := Nonedge.Input.points p i j lt e
    have hs := (pair t lt e).1
    have sub : ({d.input.atFst i j,d.input.atSnd i j}:Finset Vertex) ⊆
        univ.filter (fun k => face q i j k = true) :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,ha⟩) (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨mem_univ _,hb⟩))
    have he : univ.filter (fun k => face q i j k = true) =
        Rank.neighbors q i ∩ Rank.neighbors q j := by
      ext k; simp [face,e,Rank.neighbors]
    by
      simp only [Fast.hits,Quick.neighbors,Rank.Direct.Wide.neigh_eq (Fast.graph p),
        Rank.Direct.Fast.common_eq'] at hs
      exact ⟨le,(eq_of_subset_of_card_le sub (by rw [he,Rank.common_card,hs]; simp [le.ne])).symm⟩

theorem sorted (p : Nonedge.Input.valid q d.input = true)
    (t : allPairs (rig q d) = true) (lt : i < j) (gt : j < k) (hf : face q i j k = true) :
    Checked d q i j k :=
  have hh := (pair t lt (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1).2
  have hr : here q d i j k = true := (Fast.corners (mark_all p t) lt hf).elim
    (fun h => h.symm ▸ hh.1) (fun h => h.symm ▸ hh.2)
  checked (Fast.graph p) lt gt (((Bool.or_eq_true _ _).mp hr).resolve_left
    (fun h => Bool.false_ne_true (((Bool.not_eq_true' _).mp h).symm.trans (Nat.blt_eq.mpr gt))))

theorem order (p : Nonedge.Input.valid q d.input = true) (t : allPairs (rig q d) = true) :
    Ordered d q :=
  fun i j k jk hf w hw hx =>
    have hm := mark_all p t
    have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1)
    by
      rw [← Fast.weight_eq hm hf]
      apply Tile.sound
      cases w
      · exact (sorted p t (hx rfl) jk hf).full
      · rcases lt_or_gt_of_ne (different hh.1) with h|h
        · exact (sorted p t h jk hf).a hw
        · rcases lt_or_gt_of_ne (different hh.2) with u|u
          · exact (sorted p t h u (reverse_face hf)).b hw
          · exact (sorted p t jk u ((cyclic_face _ _ _ _).symm.trans hf)).c hw

theorem record {n a : ℕ} (h : Book.ticketOK (Census.weak.row n) d a = true)
    (e : Done rig (Census.weak.row n) d 0 22) : Book.Receipt n :=
  have hi := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2
  ⟨_,_,Book.ticket_ok h,order hi (completed e)⟩

end T22.Price.Chart.Batch.Reuse
#print axioms T22.Price.Chart.Batch.Reuse.record
