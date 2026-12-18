import T22.FaceMarkedConclusion
import T22.FaceWideRun8867
import T22.RankWideProof8867
import T22.RefWideGate9
import T22.MomentWideBound8867

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid8867 : ∀ j, Piece.costs wideWitness8867 j = true := by decide +kernel
private theorem sum8867 : Piece.enough book8867 job8867 wideUnits8867 := by unfold Piece.enough;decide +kernel

theorem closed8867 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 8867) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup8867 h
  have f : Forced Y (Census.weak.row 8867) wideWord8867 := wideForced8867
  have hc : Endgame.Holds (Endgame.marking job8867.mesh Y) job8867.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book8867 job8867 wideBank8867 wideExtra8867 wideUnits8867 s hc wideRows8867
    paid8867 sum8867 costs8867 (Tight.scanned book8867 job8867 allowance8867 s wideRows8867 (by decide +kernel) scan8867)
    (Piece.gate_total job8867 rfl rfl s (wideGateNonneg8867 s)) rfl
    (wideChecked8867 s f) (wideBound8867 s)

#print axioms closed8867
end T22.Price.Wide
