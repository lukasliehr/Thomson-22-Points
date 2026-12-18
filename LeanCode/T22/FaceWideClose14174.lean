import T22.FaceMarkedConclusion
import T22.FaceWideRun14174
import T22.RankWideProof14174
import T22.RefWideGate13
import T22.MomentWideBound14174

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14174 : ∀ j, Piece.costs wideWitness14174 j = true := by decide +kernel
private theorem sum14174 : Piece.enough book14174 job14174 wideUnits14174 := by unfold Piece.enough;decide +kernel

theorem closed14174 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14174) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14174 h
  have f : Forced Y (Census.weak.row 14174) wideWord14174 := wideForced14174
  have hc : Endgame.Holds (Endgame.marking job14174.mesh Y) job14174.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14174 job14174 wideBank14174 wideExtra14174 wideUnits14174 s hc wideRows14174
    paid14174 sum14174 costs14174 (Tight.scanned book14174 job14174 allowance14174 s wideRows14174 (by decide +kernel) scan14174)
    (Piece.gate_total job14174 rfl rfl s (wideGateNonneg14174 s)) rfl
    (wideChecked14174 s f) (wideBound14174 s)

#print axioms closed14174
end T22.Price.Wide
