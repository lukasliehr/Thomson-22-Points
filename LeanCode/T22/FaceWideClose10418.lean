import T22.FaceMarkedConclusion
import T22.FaceWideRun10418
import T22.RankWideProof10418
import T22.RefWideGate10
import T22.MomentWideBound10418

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10418 : ∀ j, Piece.costs wideWitness10418 j = true := by decide +kernel
private theorem sum10418 : Piece.enough book10418 job10418 wideUnits10418 := by unfold Piece.enough;decide +kernel

theorem closed10418 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10418) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10418 h
  have f : Forced Y (Census.weak.row 10418) wideWord10418 := wideForced10418
  have hc : Endgame.Holds (Endgame.marking job10418.mesh Y) job10418.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10418 job10418 wideBank10418 wideExtra10418 wideUnits10418 s hc wideRows10418
    paid10418 sum10418 costs10418 (Tight.scanned book10418 job10418 allowance10418 s wideRows10418 (by decide +kernel) scan10418)
    (Piece.gate_total job10418 rfl rfl s (wideGateNonneg10418 s)) rfl
    (wideChecked10418 s f) (wideBound10418 s)

#print axioms closed10418
end T22.Price.Wide
