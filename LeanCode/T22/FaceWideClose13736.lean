import T22.FaceMarkedConclusion
import T22.FaceWideRun13736
import T22.RankWideProof13736
import T22.RefWideGate12
import T22.MomentWideBound13736

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid13736 : ∀ j, Piece.costs wideWitness13736 j = true := by decide +kernel
private theorem sum13736 : Piece.enough book13736 job13736 wideUnits13736 := by unfold Piece.enough;decide +kernel

theorem closed13736 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 13736) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup13736 h
  have f : Forced Y (Census.weak.row 13736) wideWord13736 := wideForced13736
  have hc : Endgame.Holds (Endgame.marking job13736.mesh Y) job13736.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book13736 job13736 wideBank13736 wideExtra13736 wideUnits13736 s hc wideRows13736
    paid13736 sum13736 costs13736 (Tight.scanned book13736 job13736 allowance13736 s wideRows13736 (by decide +kernel) scan13736)
    (Piece.gate_total job13736 rfl rfl s (wideGateNonneg13736 s)) rfl
    (wideChecked13736 s f) (wideBound13736 s)

#print axioms closed13736
end T22.Price.Wide
