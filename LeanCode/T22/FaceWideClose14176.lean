import T22.FaceMarkedConclusion
import T22.FaceWideRun14176
import T22.RankWideProof14176
import T22.RefWideGate13
import T22.MomentWideBound14176

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14176 : ∀ j, Piece.costs wideWitness14176 j = true := by decide +kernel
private theorem sum14176 : Piece.enough book14176 job14176 wideUnits14176 := by unfold Piece.enough;decide +kernel

theorem closed14176 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14176) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14176 h
  have f : Forced Y (Census.weak.row 14176) wideWord14176 := wideForced14176
  have hc : Endgame.Holds (Endgame.marking job14176.mesh Y) job14176.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14176 job14176 wideBank14176 wideExtra14176 wideUnits14176 s hc wideRows14176
    paid14176 sum14176 costs14176 (Tight.scanned book14176 job14176 allowance14176 s wideRows14176 (by decide +kernel) scan14176)
    (Piece.gate_total job14176 rfl rfl s (wideGateNonneg14176 s)) rfl
    (wideChecked14176 s f) (wideBound14176 s)

#print axioms closed14176
end T22.Price.Wide
