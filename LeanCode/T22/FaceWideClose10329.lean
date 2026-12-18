import T22.FaceMarkedConclusion
import T22.FaceWideRun10329
import T22.RankWideProof10329
import T22.RefWideGate9
import T22.MomentWideBound10329

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10329 : ∀ j, Piece.costs wideWitness10329 j = true := by decide +kernel
private theorem sum10329 : Piece.enough book10329 job10329 wideUnits10329 := by unfold Piece.enough;decide +kernel

theorem closed10329 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10329) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10329 h
  have f : Forced Y (Census.weak.row 10329) wideWord10329 := wideForced10329
  have hc : Endgame.Holds (Endgame.marking job10329.mesh Y) job10329.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10329 job10329 wideBank10329 wideExtra10329 wideUnits10329 s hc wideRows10329
    paid10329 sum10329 costs10329 (Tight.scanned book10329 job10329 allowance10329 s wideRows10329 (by decide +kernel) scan10329)
    (Piece.gate_total job10329 rfl rfl s (wideGateNonneg10329 s)) rfl
    (wideChecked10329 s f) (wideBound10329 s)

#print axioms closed10329
end T22.Price.Wide
