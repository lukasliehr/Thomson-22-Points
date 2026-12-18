import T22.FaceMarkedConclusion
import T22.FaceWideRun6671
import T22.RankWideProof6671
import T22.RefWideGate6
import T22.MomentWideBound6671

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6671 : ∀ j, Piece.costs wideWitness6671 j = true := by decide +kernel
private theorem sum6671 : Piece.enough book6671 job6671 wideUnits6671 := by unfold Piece.enough;decide +kernel

theorem closed6671 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6671) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6671 h
  have f : Forced Y (Census.weak.row 6671) wideWord6671 := wideForced6671
  have hc : Endgame.Holds (Endgame.marking job6671.mesh Y) job6671.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6671 job6671 wideBank6671 wideExtra6671 wideUnits6671 s hc wideRows6671
    paid6671 sum6671 costs6671 (Tight.scanned book6671 job6671 allowance6671 s wideRows6671 (by decide +kernel) scan6671)
    (Piece.gate_total job6671 rfl rfl s (wideGateNonneg6671 s)) rfl
    (wideChecked6671 s f) (wideBound6671 s)

#print axioms closed6671
end T22.Price.Wide
