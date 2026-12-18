import T22.FaceMarkedConclusion
import T22.FaceWideRun14094
import T22.RankWideProof14094
import T22.RefWideGate12
import T22.MomentWideBound14094

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14094 : ∀ j, Piece.costs wideWitness14094 j = true := by decide +kernel
private theorem sum14094 : Piece.enough book14094 job14094 wideUnits14094 := by unfold Piece.enough;decide +kernel

theorem closed14094 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14094) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14094 h
  have f : Forced Y (Census.weak.row 14094) wideWord14094 := wideForced14094
  have hc : Endgame.Holds (Endgame.marking job14094.mesh Y) job14094.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14094 job14094 wideBank14094 wideExtra14094 wideUnits14094 s hc wideRows14094
    paid14094 sum14094 costs14094 (Tight.scanned book14094 job14094 allowance14094 s wideRows14094 (by decide +kernel) scan14094)
    (Piece.gate_total job14094 rfl rfl s (wideGateNonneg14094 s)) rfl
    (wideChecked14094 s f) (wideBound14094 s)

#print axioms closed14094
end T22.Price.Wide
