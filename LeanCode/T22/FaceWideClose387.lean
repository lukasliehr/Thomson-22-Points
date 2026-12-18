import T22.FaceMarkedConclusion
import T22.FaceWideRun387
import T22.RankWideProof387
import T22.RefWideGate2
import T22.MomentWideBound387

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid387 : ∀ j, Piece.costs wideWitness387 j = true := by decide +kernel
private theorem sum387 : Piece.enough book387 job387 wideUnits387 := by unfold Piece.enough;decide +kernel

theorem closed387 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 387) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup387 h
  have f : Forced Y (Census.weak.row 387) wideWord387 := wideForced387
  have hc : Endgame.Holds (Endgame.marking job387.mesh Y) job387.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book387 job387 wideBank387 wideExtra387 wideUnits387 s hc wideRows387
    paid387 sum387 costs387 (Tight.scanned book387 job387 allowance387 s wideRows387 (by decide +kernel) scan387)
    (Piece.gate_total job387 rfl rfl s (wideGateNonneg387 s)) rfl
    (wideChecked387 s f) (wideBound387 s)

#print axioms closed387
end T22.Price.Wide
