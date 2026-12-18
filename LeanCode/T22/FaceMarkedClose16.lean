import T22.FaceMarkedConclusion
import T22.FaceMarkedRun16
import T22.RankMarkedProof16
import T22.RefGateProof1
import T22.MomentMarkBound16

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid16 : ∀ j, costs witness16 j = true := by decide +kernel
private theorem sum16 : enough book16 job16 units16 := by unfold enough;decide +kernel

theorem closed16 : Solved task16 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word16 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task16.verified⟩
  have f : Forced Y (graph .r264) word16 := forced_of_check (r:=.r264) hc task16.verified
  have req : Required false Y (graph .r264) word16 := fun h => (Bool.false_ne_true h).elim
  exact conclude book16 job16 bank16 extra16 units16 s hc rows16 paid16 sum16
    costs16 (Two.scanned book16 job16 false s req rows16 (by decide +kernel) Piece.scan16)
    (gate_total job16 rfl rfl s (gateNonneg16 s)) rfl
    (checked16 s f) (bound16 s hc)

#print axioms closed16
end T22.Moment.Marked
