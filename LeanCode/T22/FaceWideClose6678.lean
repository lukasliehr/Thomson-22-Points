import T22.FaceMarkedConclusion
import T22.FaceWideRun6678
import T22.RankWideProof6678
import T22.RefWideGate7
import T22.MomentWideBound6678

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6678 : ∀ j, Piece.costs wideWitness6678 j = true := by decide +kernel
private theorem sum6678 : Piece.enough book6678 job6678 wideUnits6678 := by unfold Piece.enough;decide +kernel

theorem closed6678 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6678) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6678 h
  have f : Forced Y (Census.weak.row 6678) wideWord6678 := wideForced6678
  have hc : Endgame.Holds (Endgame.marking job6678.mesh Y) job6678.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6678 job6678 wideBank6678 wideExtra6678 wideUnits6678 s hc wideRows6678
    paid6678 sum6678 costs6678 (Tight.scanned book6678 job6678 allowance6678 s wideRows6678 (by decide +kernel) scan6678)
    (Piece.gate_total job6678 rfl rfl s (wideGateNonneg6678 s)) rfl
    (wideChecked6678 s f) (wideBound6678 s)

#print axioms closed6678
end T22.Price.Wide
