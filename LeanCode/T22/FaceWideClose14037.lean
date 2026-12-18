import T22.FaceMarkedConclusion
import T22.FaceWideRun14037
import T22.RankWideProof14037
import T22.RefWideGate12
import T22.MomentWideBound14037

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14037 : ∀ j, Piece.costs wideWitness14037 j = true := by decide +kernel
private theorem sum14037 : Piece.enough book14037 job14037 wideUnits14037 := by unfold Piece.enough;decide +kernel

theorem closed14037 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14037) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14037 h
  have f : Forced Y (Census.weak.row 14037) wideWord14037 := wideForced14037
  have hc : Endgame.Holds (Endgame.marking job14037.mesh Y) job14037.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14037 job14037 wideBank14037 wideExtra14037 wideUnits14037 s hc wideRows14037
    paid14037 sum14037 costs14037 (Tight.scanned book14037 job14037 allowance14037 s wideRows14037 (by decide +kernel) scan14037)
    (Piece.gate_total job14037 rfl rfl s (wideGateNonneg14037 s)) rfl
    (wideChecked14037 s f) (wideBound14037 s)

#print axioms closed14037
end T22.Price.Wide
