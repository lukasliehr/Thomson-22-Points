import T22.FaceMarkedConclusion
import T22.FaceWideRun14097
import T22.RankWideProof14097
import T22.RefWideGate12
import T22.MomentWideBound14097

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14097 : ∀ j, Piece.costs wideWitness14097 j = true := by decide +kernel
private theorem sum14097 : Piece.enough book14097 job14097 wideUnits14097 := by unfold Piece.enough;decide +kernel

theorem closed14097 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14097) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14097 h
  have f : Forced Y (Census.weak.row 14097) wideWord14097 := wideForced14097
  have hc : Endgame.Holds (Endgame.marking job14097.mesh Y) job14097.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14097 job14097 wideBank14097 wideExtra14097 wideUnits14097 s hc wideRows14097
    paid14097 sum14097 costs14097 (Tight.scanned book14097 job14097 allowance14097 s wideRows14097 (by decide +kernel) scan14097)
    (Piece.gate_total job14097 rfl rfl s (wideGateNonneg14097 s)) rfl
    (wideChecked14097 s f) (wideBound14097 s)

#print axioms closed14097
end T22.Price.Wide
