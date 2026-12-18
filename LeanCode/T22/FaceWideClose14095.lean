import T22.FaceMarkedConclusion
import T22.FaceWideRun14095
import T22.RankWideProof14095
import T22.RefWideGate12
import T22.MomentWideBound14095

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid14095 : ∀ j, Piece.costs wideWitness14095 j = true := by decide +kernel
private theorem sum14095 : Piece.enough book14095 job14095 wideUnits14095 := by unfold Piece.enough;decide +kernel

theorem closed14095 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 14095) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup14095 h
  have f : Forced Y (Census.weak.row 14095) wideWord14095 := wideForced14095
  have hc : Endgame.Holds (Endgame.marking job14095.mesh Y) job14095.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book14095 job14095 wideBank14095 wideExtra14095 wideUnits14095 s hc wideRows14095
    paid14095 sum14095 costs14095 (Tight.scanned book14095 job14095 allowance14095 s wideRows14095 (by decide +kernel) scan14095)
    (Piece.gate_total job14095 rfl rfl s (wideGateNonneg14095 s)) rfl
    (wideChecked14095 s f) (wideBound14095 s)

#print axioms closed14095
end T22.Price.Wide
