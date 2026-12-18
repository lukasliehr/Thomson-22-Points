import T22.FaceMarkedConclusion
import T22.FaceWideRun9328
import T22.RankWideProof9328
import T22.RefWideGate9
import T22.MomentWideBound9328

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid9328 : ∀ j, Piece.costs wideWitness9328 j = true := by decide +kernel
private theorem sum9328 : Piece.enough book9328 job9328 wideUnits9328 := by unfold Piece.enough;decide +kernel

theorem closed9328 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 9328) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup9328 h
  have f : Forced Y (Census.weak.row 9328) wideWord9328 := wideForced9328
  have hc : Endgame.Holds (Endgame.marking job9328.mesh Y) job9328.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book9328 job9328 wideBank9328 wideExtra9328 wideUnits9328 s hc wideRows9328
    paid9328 sum9328 costs9328 (Tight.scanned book9328 job9328 allowance9328 s wideRows9328 (by decide +kernel) scan9328)
    (Piece.gate_total job9328 rfl rfl s (wideGateNonneg9328 s)) rfl
    (wideChecked9328 s f) (wideBound9328 s)

#print axioms closed9328
end T22.Price.Wide
