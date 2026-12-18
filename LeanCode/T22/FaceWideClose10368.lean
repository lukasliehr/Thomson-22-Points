import T22.FaceMarkedConclusion
import T22.FaceWideRun10368
import T22.RankWideProof10368
import T22.RefWideGate10
import T22.MomentWideBound10368

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10368 : ∀ j, Piece.costs wideWitness10368 j = true := by decide +kernel
private theorem sum10368 : Piece.enough book10368 job10368 wideUnits10368 := by unfold Piece.enough;decide +kernel

theorem closed10368 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10368) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10368 h
  have f : Forced Y (Census.weak.row 10368) wideWord10368 := wideForced10368
  have hc : Endgame.Holds (Endgame.marking job10368.mesh Y) job10368.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10368 job10368 wideBank10368 wideExtra10368 wideUnits10368 s hc wideRows10368
    paid10368 sum10368 costs10368 (Tight.scanned book10368 job10368 allowance10368 s wideRows10368 (by decide +kernel) scan10368)
    (Piece.gate_total job10368 rfl rfl s (wideGateNonneg10368 s)) rfl
    (wideChecked10368 s f) (wideBound10368 s)

#print axioms closed10368
end T22.Price.Wide
