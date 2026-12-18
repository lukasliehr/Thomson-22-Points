import T22.FaceMarkedConclusion
import T22.FaceWideRun14293
import T22.RankWideProof14293
import T22.RefWideGate13
import T22.MomentWideBound14293

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14293 : ∀ j, Piece.costs wideWitness14293 j = true := by decide +kernel
private theorem sum14293 : Piece.enough book14293 job14293 wideUnits14293 := by unfold Piece.enough;decide +kernel

theorem closed14293 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14293) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14293 h
  have f : Forced Y (Census.weak.row 14293) wideWord14293 := wideForced14293
  have hc : Endgame.Holds (Endgame.marking job14293.mesh Y) job14293.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14293 job14293 wideBank14293 wideExtra14293 wideUnits14293 s hc wideRows14293
    paid14293 sum14293 costs14293 (Tight.scanned book14293 job14293 allowance14293 s wideRows14293 (by decide +kernel) scan14293)
    (Piece.gate_total job14293 rfl rfl s (wideGateNonneg14293 s)) rfl
    (wideChecked14293 s f) (wideBound14293 s)

#print axioms closed14293
end T22.Price.Wide
