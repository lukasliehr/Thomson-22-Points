import T22.FaceMarkedConclusion
import T22.FaceWideRun10334
import T22.RankWideProof10334
import T22.RefWideGate9
import T22.MomentWideBound10334

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10334 : ∀ j, Piece.costs wideWitness10334 j = true := by decide +kernel
private theorem sum10334 : Piece.enough book10334 job10334 wideUnits10334 := by unfold Piece.enough;decide +kernel

theorem closed10334 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10334) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10334 h
  have f : Forced Y (Census.weak.row 10334) wideWord10334 := wideForced10334
  have hc : Endgame.Holds (Endgame.marking job10334.mesh Y) job10334.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10334 job10334 wideBank10334 wideExtra10334 wideUnits10334 s hc wideRows10334
    paid10334 sum10334 costs10334 (Tight.scanned book10334 job10334 allowance10334 s wideRows10334 (by decide +kernel) scan10334)
    (Piece.gate_total job10334 rfl rfl s (wideGateNonneg10334 s)) rfl
    (wideChecked10334 s f) (wideBound10334 s)

#print axioms closed10334
end T22.Price.Wide
