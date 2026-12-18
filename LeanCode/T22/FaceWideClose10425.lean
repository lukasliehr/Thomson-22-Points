import T22.FaceMarkedConclusion
import T22.FaceWideRun10425
import T22.RankWideProof10425
import T22.RefWideGate10
import T22.MomentWideBound10425

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10425 : ∀ j, Piece.costs wideWitness10425 j = true := by decide +kernel
private theorem sum10425 : Piece.enough book10425 job10425 wideUnits10425 := by unfold Piece.enough;decide +kernel

theorem closed10425 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10425) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10425 h
  have f : Forced Y (Census.weak.row 10425) wideWord10425 := wideForced10425
  have hc : Endgame.Holds (Endgame.marking job10425.mesh Y) job10425.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10425 job10425 wideBank10425 wideExtra10425 wideUnits10425 s hc wideRows10425
    paid10425 sum10425 costs10425 (Tight.scanned book10425 job10425 allowance10425 s wideRows10425 (by decide +kernel) scan10425)
    (Piece.gate_total job10425 rfl rfl s (wideGateNonneg10425 s)) rfl
    (wideChecked10425 s f) (wideBound10425 s)

#print axioms closed10425
end T22.Price.Wide
