import T22.FaceMarkedConclusion
import T22.FaceWideRun10243
import T22.RankWideProof10243
import T22.RefWideGate9
import T22.MomentWideBound10243

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10243 : ∀ j, Piece.costs wideWitness10243 j = true := by decide +kernel
private theorem sum10243 : Piece.enough book10243 job10243 wideUnits10243 := by unfold Piece.enough;decide +kernel

theorem closed10243 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10243) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10243 h
  have f : Forced Y (Census.weak.row 10243) wideWord10243 := wideForced10243
  have hc : Endgame.Holds (Endgame.marking job10243.mesh Y) job10243.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10243 job10243 wideBank10243 wideExtra10243 wideUnits10243 s hc wideRows10243
    paid10243 sum10243 costs10243 (Tight.scanned book10243 job10243 allowance10243 s wideRows10243 (by decide +kernel) scan10243)
    (Piece.gate_total job10243 rfl rfl s (wideGateNonneg10243 s)) rfl
    (wideChecked10243 s f) (wideBound10243 s)

#print axioms closed10243
end T22.Price.Wide
