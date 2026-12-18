import T22.FaceMarkedConclusion
import T22.FaceWideRun12264
import T22.RankWideProof12264
import T22.RefWideGate11
import T22.MomentWideBound12264

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid12264 : ∀ j, Piece.costs wideWitness12264 j = true := by decide +kernel
private theorem sum12264 : Piece.enough book12264 job12264 wideUnits12264 := by unfold Piece.enough;decide +kernel

theorem closed12264 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 12264) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup12264 h
  have f : Forced Y (Census.weak.row 12264) wideWord12264 := wideForced12264
  have hc : Endgame.Holds (Endgame.marking job12264.mesh Y) job12264.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book12264 job12264 wideBank12264 wideExtra12264 wideUnits12264 s hc wideRows12264
    paid12264 sum12264 costs12264 (Tight.scanned book12264 job12264 allowance12264 s wideRows12264 (by decide +kernel) scan12264)
    (Piece.gate_total job12264 rfl rfl s (wideGateNonneg12264 s)) rfl
    (wideChecked12264 s f) (wideBound12264 s)

#print axioms closed12264
end T22.Price.Wide
