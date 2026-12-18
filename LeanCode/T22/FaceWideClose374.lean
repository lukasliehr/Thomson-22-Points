import T22.FaceMarkedConclusion
import T22.FaceWideRun374
import T22.RankWideProof374
import T22.RefWideGate0
import T22.MomentWideBound374

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid374 : ∀ j, Piece.costs wideWitness374 j = true := by decide +kernel
private theorem sum374 : Piece.enough book374 job374 wideUnits374 := by unfold Piece.enough;decide +kernel

theorem closed374 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 374) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup374 h
  have f : Forced Y (Census.weak.row 374) wideWord374 := wideForced374
  have hc : Endgame.Holds (Endgame.marking job374.mesh Y) job374.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book374 job374 wideBank374 wideExtra374 wideUnits374 s hc wideRows374
    paid374 sum374 costs374 (scanned book374 job374 allowance374 s wideRows374 (by decide +kernel) scan374)
    (Piece.gate_total job374 rfl rfl s (wideGateNonneg374 s)) rfl
    (wideChecked374 s f) (wideBound374 s)

#print axioms closed374
end T22.Price.Wide
