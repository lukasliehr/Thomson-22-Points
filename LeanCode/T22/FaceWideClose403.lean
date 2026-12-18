import T22.FaceMarkedConclusion
import T22.FaceWideRun403
import T22.RankWideProof403
import T22.RefWideGate2
import T22.MomentWideBound403

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid403 : ∀ j, Piece.costs wideWitness403 j = true := by decide +kernel
private theorem sum403 : Piece.enough book403 job403 wideUnits403 := by unfold Piece.enough;decide +kernel

theorem closed403 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 403) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup403 h
  have f : Forced Y (Census.weak.row 403) wideWord403 := wideForced403
  have hc : Endgame.Holds (Endgame.marking job403.mesh Y) job403.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book403 job403 wideBank403 wideExtra403 wideUnits403 s hc wideRows403
    paid403 sum403 costs403 (Tight.scanned book403 job403 allowance403 s wideRows403 (by decide +kernel) scan403)
    (Piece.gate_total job403 rfl rfl s (wideGateNonneg403 s)) rfl
    (wideChecked403 s f) (wideBound403 s)

#print axioms closed403
end T22.Price.Wide
