import T22.FaceMarkedConclusion
import T22.FaceWideRun6926
import T22.RankWideProof6926
import T22.RefWideGate7
import T22.MomentWideBound6926

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6926 : ∀ j, Piece.costs wideWitness6926 j = true := by decide +kernel
private theorem sum6926 : Piece.enough book6926 job6926 wideUnits6926 := by unfold Piece.enough;decide +kernel

theorem closed6926 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6926) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6926 h
  have f : Forced Y (Census.weak.row 6926) wideWord6926 := wideForced6926
  have hc : Endgame.Holds (Endgame.marking job6926.mesh Y) job6926.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6926 job6926 wideBank6926 wideExtra6926 wideUnits6926 s hc wideRows6926
    paid6926 sum6926 costs6926 (Tight.scanned book6926 job6926 allowance6926 s wideRows6926 (by decide +kernel) scan6926)
    (Piece.gate_total job6926 rfl rfl s (wideGateNonneg6926 s)) rfl
    (wideChecked6926 s f) (wideBound6926 s)

#print axioms closed6926
end T22.Price.Wide
