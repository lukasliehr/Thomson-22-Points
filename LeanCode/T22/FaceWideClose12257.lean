import T22.FaceMarkedConclusion
import T22.FaceWideRun12257
import T22.RankWideProof12257
import T22.RefWideGate11
import T22.MomentWideBound12257

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12257 : ∀ j, Piece.costs wideWitness12257 j = true := by decide +kernel
private theorem sum12257 : Piece.enough book12257 job12257 wideUnits12257 := by unfold Piece.enough;decide +kernel

theorem closed12257 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12257) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12257 h
  have f : Forced Y (Census.weak.row 12257) wideWord12257 := wideForced12257
  have hc : Endgame.Holds (Endgame.marking job12257.mesh Y) job12257.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12257 job12257 wideBank12257 wideExtra12257 wideUnits12257 s hc wideRows12257
    paid12257 sum12257 costs12257 (Tight.scanned book12257 job12257 allowance12257 s wideRows12257 (by decide +kernel) scan12257)
    (Piece.gate_total job12257 rfl rfl s (wideGateNonneg12257 s)) rfl
    (wideChecked12257 s f) (wideBound12257 s)

#print axioms closed12257
end T22.Price.Wide
