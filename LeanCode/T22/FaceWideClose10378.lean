import T22.FaceMarkedConclusion
import T22.FaceWideRun10378
import T22.RankWideProof10378
import T22.RefWideGate10
import T22.MomentWideBound10378

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10378 : ∀ j, Piece.costs wideWitness10378 j = true := by decide +kernel
private theorem sum10378 : Piece.enough book10378 job10378 wideUnits10378 := by unfold Piece.enough;decide +kernel

theorem closed10378 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10378) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10378 h
  have f : Forced Y (Census.weak.row 10378) wideWord10378 := wideForced10378
  have hc : Endgame.Holds (Endgame.marking job10378.mesh Y) job10378.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10378 job10378 wideBank10378 wideExtra10378 wideUnits10378 s hc wideRows10378
    paid10378 sum10378 costs10378 (Tight.scanned book10378 job10378 allowance10378 s wideRows10378 (by decide +kernel) scan10378)
    (Piece.gate_total job10378 rfl rfl s (wideGateNonneg10378 s)) rfl
    (wideChecked10378 s f) (wideBound10378 s)

#print axioms closed10378
end T22.Price.Wide
