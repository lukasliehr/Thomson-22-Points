import T22.FaceMarkedConclusion
import T22.FaceWideRun10412
import T22.RankWideProof10412
import T22.RefWideGate10
import T22.MomentWideBound10412

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10412 : ∀ j, Piece.costs wideWitness10412 j = true := by decide +kernel
private theorem sum10412 : Piece.enough book10412 job10412 wideUnits10412 := by unfold Piece.enough;decide +kernel

theorem closed10412 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10412) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10412 h
  have f : Forced Y (Census.weak.row 10412) wideWord10412 := wideForced10412
  have hc : Endgame.Holds (Endgame.marking job10412.mesh Y) job10412.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10412 job10412 wideBank10412 wideExtra10412 wideUnits10412 s hc wideRows10412
    paid10412 sum10412 costs10412 (Tight.scanned book10412 job10412 allowance10412 s wideRows10412 (by decide +kernel) scan10412)
    (Piece.gate_total job10412 rfl rfl s (wideGateNonneg10412 s)) rfl
    (wideChecked10412 s f) (wideBound10412 s)

#print axioms closed10412
end T22.Price.Wide
