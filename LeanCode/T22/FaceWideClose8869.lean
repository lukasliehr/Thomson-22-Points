import T22.FaceMarkedConclusion
import T22.FaceWideRun8869
import T22.RankWideProof8869
import T22.RefWideGate9
import T22.MomentWideBound8869

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid8869 : ∀ j, Piece.costs wideWitness8869 j = true := by decide +kernel
private theorem sum8869 : Piece.enough book8869 job8869 wideUnits8869 := by unfold Piece.enough;decide +kernel

theorem closed8869 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 8869) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup8869 h
  have f : Forced Y (Census.weak.row 8869) wideWord8869 := wideForced8869
  have hc : Endgame.Holds (Endgame.marking job8869.mesh Y) job8869.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book8869 job8869 wideBank8869 wideExtra8869 wideUnits8869 s hc wideRows8869
    paid8869 sum8869 costs8869 (Tight.scanned book8869 job8869 allowance8869 s wideRows8869 (by decide +kernel) scan8869)
    (Piece.gate_total job8869 rfl rfl s (wideGateNonneg8869 s)) rfl
    (wideChecked8869 s f) (wideBound8869 s)

#print axioms closed8869
end T22.Price.Wide
