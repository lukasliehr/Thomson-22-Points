import T22.FaceMarkedConclusion
import T22.FaceWideRun457
import T22.RankWideProof457
import T22.RefWideGate2
import T22.MomentWideBound457

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid457 : ∀ j, Piece.costs wideWitness457 j = true := by decide +kernel
private theorem sum457 : Piece.enough book457 job457 wideUnits457 := by unfold Piece.enough;decide +kernel

theorem closed457 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 457) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup457 h
  have f : Forced Y (Census.weak.row 457) wideWord457 := wideForced457
  have hc : Endgame.Holds (Endgame.marking job457.mesh Y) job457.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book457 job457 wideBank457 wideExtra457 wideUnits457 s hc wideRows457
    paid457 sum457 costs457 (Tight.scanned book457 job457 allowance457 s wideRows457 (by decide +kernel) scan457)
    (Piece.gate_total job457 rfl rfl s (wideGateNonneg457 s)) rfl
    (wideChecked457 s f) (wideBound457 s)

#print axioms closed457
end T22.Price.Wide
