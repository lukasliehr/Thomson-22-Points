import T22.FaceMarkedConclusion
import T22.FaceWideRun14217
import T22.RankWideProof14217
import T22.RefWideGate13
import T22.MomentWideBound14217

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14217 : ∀ j, Piece.costs wideWitness14217 j = true := by decide +kernel
private theorem sum14217 : Piece.enough book14217 job14217 wideUnits14217 := by unfold Piece.enough;decide +kernel

theorem closed14217 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14217) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14217 h
  have f : Forced Y (Census.weak.row 14217) wideWord14217 := wideForced14217
  have hc : Endgame.Holds (Endgame.marking job14217.mesh Y) job14217.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14217 job14217 wideBank14217 wideExtra14217 wideUnits14217 s hc wideRows14217
    paid14217 sum14217 costs14217 (Tight.scanned book14217 job14217 allowance14217 s wideRows14217 (by decide +kernel) scan14217)
    (Piece.gate_total job14217 rfl rfl s (wideGateNonneg14217 s)) rfl
    (wideChecked14217 s f) (wideBound14217 s)

#print axioms closed14217
end T22.Price.Wide
