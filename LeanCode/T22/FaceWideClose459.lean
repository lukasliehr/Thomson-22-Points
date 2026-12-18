import T22.FaceMarkedConclusion
import T22.FaceWideRun459
import T22.RankWideProof459
import T22.RefWideGate3
import T22.MomentWideBound459

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid459 : ∀ j, Piece.costs wideWitness459 j = true := by decide +kernel
private theorem sum459 : Piece.enough book459 job459 wideUnits459 := by unfold Piece.enough;decide +kernel

theorem closed459 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 459) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup459 h
  have f : Forced Y (Census.weak.row 459) wideWord459 := wideForced459
  have hc : Endgame.Holds (Endgame.marking job459.mesh Y) job459.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book459 job459 wideBank459 wideExtra459 wideUnits459 s hc wideRows459
    paid459 sum459 costs459 (Tight.scanned book459 job459 allowance459 s wideRows459 (by decide +kernel) scan459)
    (Piece.gate_total job459 rfl rfl s (wideGateNonneg459 s)) rfl
    (wideChecked459 s f) (wideBound459 s)

#print axioms closed459
end T22.Price.Wide
