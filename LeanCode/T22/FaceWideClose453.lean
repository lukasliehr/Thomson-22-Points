import T22.FaceMarkedConclusion
import T22.FaceWideRun453
import T22.RankWideProof453
import T22.RefWideGate2
import T22.MomentWideBound453

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid453 : ∀ j, Piece.costs wideWitness453 j = true := by decide +kernel
private theorem sum453 : Piece.enough book453 job453 wideUnits453 := by unfold Piece.enough;decide +kernel

theorem closed453 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 453) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup453 h
  have f : Forced Y (Census.weak.row 453) wideWord453 := wideForced453
  have hc : Endgame.Holds (Endgame.marking job453.mesh Y) job453.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book453 job453 wideBank453 wideExtra453 wideUnits453 s hc wideRows453
    paid453 sum453 costs453 (Tight.scanned book453 job453 allowance453 s wideRows453 (by decide +kernel) scan453)
    (Piece.gate_total job453 rfl rfl s (wideGateNonneg453 s)) rfl
    (wideChecked453 s f) (wideBound453 s)

#print axioms closed453
end T22.Price.Wide
