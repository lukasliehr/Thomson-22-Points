import T22.FaceMarkedConclusion
import T22.FaceWideRun342
import T22.RankWideProof342
import T22.RefWideGate1
import T22.MomentWideBound342

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid342 : ∀ j, Piece.costs wideWitness342 j = true := by decide +kernel
private theorem sum342 : Piece.enough book342 job342 wideUnits342 := by unfold Piece.enough;decide +kernel

theorem closed342 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 342) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup342 h
  have f : Forced Y (Census.weak.row 342) wideWord342 := wideForced342
  have hc : Endgame.Holds (Endgame.marking job342.mesh Y) job342.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book342 job342 wideBank342 wideExtra342 wideUnits342 s hc wideRows342
    paid342 sum342 costs342 (Tight.scanned book342 job342 allowance342 s wideRows342 (by decide +kernel) scan342)
    (Piece.gate_total job342 rfl rfl s (wideGateNonneg342 s)) rfl
    (wideChecked342 s f) (wideBound342 s)

#print axioms closed342
end T22.Price.Wide
