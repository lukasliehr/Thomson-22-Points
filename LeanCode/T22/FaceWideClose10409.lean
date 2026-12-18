import T22.FaceMarkedConclusion
import T22.FaceWideRun10409
import T22.RankWideProof10409
import T22.RefWideGate10
import T22.MomentWideBound10409

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10409 : ∀ j, Piece.costs wideWitness10409 j = true := by decide +kernel
private theorem sum10409 : Piece.enough book10409 job10409 wideUnits10409 := by unfold Piece.enough;decide +kernel

theorem closed10409 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10409) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10409 h
  have f : Forced Y (Census.weak.row 10409) wideWord10409 := wideForced10409
  have hc : Endgame.Holds (Endgame.marking job10409.mesh Y) job10409.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10409 job10409 wideBank10409 wideExtra10409 wideUnits10409 s hc wideRows10409
    paid10409 sum10409 costs10409 (Tight.scanned book10409 job10409 allowance10409 s wideRows10409 (by decide +kernel) scan10409)
    (Piece.gate_total job10409 rfl rfl s (wideGateNonneg10409 s)) rfl
    (wideChecked10409 s f) (wideBound10409 s)

#print axioms closed10409
end T22.Price.Wide
