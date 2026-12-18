import T22.FaceMarkedConclusion
import T22.FaceWideRun6676
import T22.RankWideProof6676
import T22.RefWideGate6
import T22.MomentWideBound6676

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6676 : ∀ j, Piece.costs wideWitness6676 j = true := by decide +kernel
private theorem sum6676 : Piece.enough book6676 job6676 wideUnits6676 := by unfold Piece.enough;decide +kernel

theorem closed6676 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6676) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6676 h
  have f : Forced Y (Census.weak.row 6676) wideWord6676 := wideForced6676
  have hc : Endgame.Holds (Endgame.marking job6676.mesh Y) job6676.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6676 job6676 wideBank6676 wideExtra6676 wideUnits6676 s hc wideRows6676
    paid6676 sum6676 costs6676 (Tight.scanned book6676 job6676 allowance6676 s wideRows6676 (by decide +kernel) scan6676)
    (Piece.gate_total job6676 rfl rfl s (wideGateNonneg6676 s)) rfl
    (wideChecked6676 s f) (wideBound6676 s)

#print axioms closed6676
end T22.Price.Wide
