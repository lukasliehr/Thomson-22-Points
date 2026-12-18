import T22.FaceMarkedConclusion
import T22.FaceWideRun10345
import T22.RankWideProof10345
import T22.RefWideGate10
import T22.MomentWideBound10345

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10345 : ∀ j, Piece.costs wideWitness10345 j = true := by decide +kernel
private theorem sum10345 : Piece.enough book10345 job10345 wideUnits10345 := by unfold Piece.enough;decide +kernel

theorem closed10345 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10345) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10345 h
  have f : Forced Y (Census.weak.row 10345) wideWord10345 := wideForced10345
  have hc : Endgame.Holds (Endgame.marking job10345.mesh Y) job10345.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10345 job10345 wideBank10345 wideExtra10345 wideUnits10345 s hc wideRows10345
    paid10345 sum10345 costs10345 (Tight.scanned book10345 job10345 allowance10345 s wideRows10345 (by decide +kernel) scan10345)
    (Piece.gate_total job10345 rfl rfl s (wideGateNonneg10345 s)) rfl
    (wideChecked10345 s f) (wideBound10345 s)

#print axioms closed10345
end T22.Price.Wide
