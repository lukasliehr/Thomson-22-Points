import T22.FaceMarkedConclusion
import T22.FaceMarkedRun48
import T22.RankMarkedProof48
import T22.RefGateProof4
import T22.MomentMarkBound48

namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Piece

set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option Elab.async false

private theorem paid48 : ∀ j, costs witness48 j = true := by decide +kernel
private theorem sum48 : enough book48 job48 units48 := by unfold enough;decide +kernel

theorem closed48 : Solved task48 := by
  intro Y hy hc
  have s : Setup Y (graph .r264) word48 :=
    ⟨hy,Interval.certified hy.s hy.c.gaps hc task48.verified⟩
  have f : Forced Y (graph .r264) word48 := forced_of_check (r:=.r264) hc task48.verified
  have req : Required false Y (graph .r264) word48 := fun h => (Bool.false_ne_true h).elim
  exact conclude book48 job48 bank48 extra48 units48 s hc rows48 paid48 sum48
    costs48 (Two.scanned book48 job48 false s req rows48 (by decide +kernel) Piece.scan48)
    (gate_total job48 rfl rfl s (gateNonneg48 s)) rfl
    (checked48 s f) (bound48 s hc)

#print axioms closed48
end T22.Moment.Marked
