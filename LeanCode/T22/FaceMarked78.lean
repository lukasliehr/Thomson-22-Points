import T22.FaceMarkedLive
import T22.MomentCheck7

/-! In row 78 exactly one unordered edge can be inserted.
The weak branch is nonempty, so this edge is indeed inserted. -/
namespace T22.Labelled.Seal.Marked.Piece
open Moment.Marked Moment.Interval Rank.Labels

set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

theorem singleton78 : ∀ i j, offered (Census.graph .r264) word78 i j = true →
    (i = 3 ∧ j = 11) ∨ (i = 11 ∧ j = 3) := by decide +kernel

theorem exact78 {Y : Config} (s : Setup Y (Census.graph .r264) word78) :
    Exact Y (Census.graph .r264) word78 := by
  have h : ∃ i j, j ∈ Price.actual Y (Census.graph .r264) i := by
    by_contra r
    exact s.weak fun i j e => le_of_not_gt fun t => r ⟨i,j,Price.inserted.mpr ⟨e,t⟩⟩
  obtain ⟨u,v,t⟩ := h
  have edge : 11 ∈ Price.actual Y (Census.graph .r264) 3 := by
    rcases singleton78 u v (included s t) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact t
    · exact Price.reverse.mp t
  intro i j e
  rcases singleton78 i j e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  · exact Price.reverse.mpr edge

end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.exact78
