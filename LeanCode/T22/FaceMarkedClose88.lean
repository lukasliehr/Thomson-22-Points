import T22.FaceMarkedConclusion
import T22.FaceMarkedRun88
import T22.RankMarkedProof88
import T22.RefGateProof8
import T22.MomentMarkBound88

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid88 : ∀ j, costs witness88 j = true := by decide +kernel
private theorem sum88 : enough book88 job88 units88 := by unfold enough;decide +kernel

theorem closed88 : Solved task88 := by
  intro Y hy hc
  have s : Setup Y (graph .r262) word88 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task88.verified⟩
  have f : Forced Y (graph .r262) word88 := forced_of_check (r:=.r262) hc task88.verified
  have req : Required false Y (graph .r262) word88 := fun h => (Bool.false_ne_true h).elim
  exact conclude book88 job88 bank88 extra88 units88 s hc rows88 paid88 sum88
    costs88 (Two.scanned book88 job88 false s req rows88 (by decide +kernel) Piece.scan88)
    (gate_total job88 rfl rfl s (gateNonneg88 s)) rfl
    (checked88 s f) (bound88 s hc)

#print axioms closed88
end T22.Moment.Marked
