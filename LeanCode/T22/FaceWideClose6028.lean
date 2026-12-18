import T22.FaceMarkedConclusion
import T22.FaceWideRun6028
import T22.RankWideProof6028
import T22.RefWideGate6
import T22.MomentWideBound6028

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6028 : ∀ j, Piece.costs wideWitness6028 j = true := by decide +kernel
private theorem sum6028 : Piece.enough book6028 job6028 wideUnits6028 := by unfold Piece.enough;decide +kernel

theorem closed6028 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6028) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6028 h
  have f : Forced Y (Census.weak.row 6028) wideWord6028 := wideForced6028
  have hc : Endgame.Holds (Endgame.marking job6028.mesh Y) job6028.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6028 job6028 wideBank6028 wideExtra6028 wideUnits6028 s hc wideRows6028
    paid6028 sum6028 costs6028 (Tight.scanned book6028 job6028 allowance6028 s wideRows6028 (by decide +kernel) scan6028)
    (Piece.gate_total job6028 rfl rfl s (wideGateNonneg6028 s)) rfl
    (wideChecked6028 s f) (wideBound6028 s)

#print axioms closed6028
end T22.Price.Wide
