import T22.FaceMarkedConclusion
import T22.FaceWideRun345
import T22.RankWideProof345
import T22.RefWideGate1
import T22.MomentWideBound345

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid345 : ∀ j, Piece.costs wideWitness345 j = true := by decide +kernel
private theorem sum345 : Piece.enough book345 job345 wideUnits345 := by unfold Piece.enough;decide +kernel

theorem closed345 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 345) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup345 h
  have f : Forced Y (Census.weak.row 345) wideWord345 := wideForced345
  have hc : Endgame.Holds (Endgame.marking job345.mesh Y) job345.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book345 job345 wideBank345 wideExtra345 wideUnits345 s hc wideRows345
    paid345 sum345 costs345 (Tight.scanned book345 job345 allowance345 s wideRows345 (by decide +kernel) scan345)
    (Piece.gate_total job345 rfl rfl s (wideGateNonneg345 s)) rfl
    (wideChecked345 s f) (wideBound345 s)

#print axioms closed345
end T22.Price.Wide
