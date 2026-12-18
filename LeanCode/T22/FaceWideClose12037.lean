import T22.FaceMarkedConclusion
import T22.FaceWideRun12037
import T22.RankWideProof12037
import T22.RefWideGate11
import T22.MomentWideBound12037

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12037 : ∀ j, Piece.costs wideWitness12037 j = true := by decide +kernel
private theorem sum12037 : Piece.enough book12037 job12037 wideUnits12037 := by unfold Piece.enough;decide +kernel

theorem closed12037 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12037) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12037 h
  have f : Forced Y (Census.weak.row 12037) wideWord12037 := wideForced12037
  have hc : Endgame.Holds (Endgame.marking job12037.mesh Y) job12037.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12037 job12037 wideBank12037 wideExtra12037 wideUnits12037 s hc wideRows12037
    paid12037 sum12037 costs12037 (Tight.scanned book12037 job12037 allowance12037 s wideRows12037 (by decide +kernel) scan12037)
    (Piece.gate_total job12037 rfl rfl s (wideGateNonneg12037 s)) rfl
    (wideChecked12037 s f) (wideBound12037 s)

#print axioms closed12037
end T22.Price.Wide
