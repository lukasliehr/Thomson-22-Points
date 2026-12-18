import T22.FaceMarkedConclusion
import T22.FaceWideRun10347
import T22.RankWideProof10347
import T22.RefWideGate10
import T22.MomentWideBound10347

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10347 : ∀ j, Piece.costs wideWitness10347 j = true := by decide +kernel
private theorem sum10347 : Piece.enough book10347 job10347 wideUnits10347 := by unfold Piece.enough;decide +kernel

theorem closed10347 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10347) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10347 h
  have f : Forced Y (Census.weak.row 10347) wideWord10347 := wideForced10347
  have hc : Endgame.Holds (Endgame.marking job10347.mesh Y) job10347.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10347 job10347 wideBank10347 wideExtra10347 wideUnits10347 s hc wideRows10347
    paid10347 sum10347 costs10347 (Tight.scanned book10347 job10347 allowance10347 s wideRows10347 (by decide +kernel) scan10347)
    (Piece.gate_total job10347 rfl rfl s (wideGateNonneg10347 s)) rfl
    (wideChecked10347 s f) (wideBound10347 s)

#print axioms closed10347
end T22.Price.Wide
