import T22.FaceMarkedConclusion
import T22.FaceWideRun14236
import T22.RankWideProof14236
import T22.RefWideGate13
import T22.MomentWideBound14236

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14236 : ∀ j, Piece.costs wideWitness14236 j = true := by decide +kernel
private theorem sum14236 : Piece.enough book14236 job14236 wideUnits14236 := by unfold Piece.enough;decide +kernel

theorem closed14236 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14236) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14236 h
  have f : Forced Y (Census.weak.row 14236) wideWord14236 := wideForced14236
  have hc : Endgame.Holds (Endgame.marking job14236.mesh Y) job14236.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14236 job14236 wideBank14236 wideExtra14236 wideUnits14236 s hc wideRows14236
    paid14236 sum14236 costs14236 (Tight.scanned book14236 job14236 allowance14236 s wideRows14236 (by decide +kernel) scan14236)
    (Piece.gate_total job14236 rfl rfl s (wideGateNonneg14236 s)) rfl
    (wideChecked14236 s f) (wideBound14236 s)

#print axioms closed14236
end T22.Price.Wide
