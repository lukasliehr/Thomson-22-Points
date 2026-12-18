import T22.FaceMarkedConclusion
import T22.FaceWideRun458
import T22.RankWideProof458
import T22.RefWideGate3
import T22.MomentWideBound458

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid458 : ∀ j, Piece.costs wideWitness458 j = true := by decide +kernel
private theorem sum458 : Piece.enough book458 job458 wideUnits458 := by unfold Piece.enough;decide +kernel

theorem closed458 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 458) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup458 h
  have f : Forced Y (Census.weak.row 458) wideWord458 := wideForced458
  have hc : Endgame.Holds (Endgame.marking job458.mesh Y) job458.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book458 job458 wideBank458 wideExtra458 wideUnits458 s hc wideRows458
    paid458 sum458 costs458 (Tight.scanned book458 job458 allowance458 s wideRows458 (by decide +kernel) scan458)
    (Piece.gate_total job458 rfl rfl s (wideGateNonneg458 s)) rfl
    (wideChecked458 s f) (wideBound458 s)

#print axioms closed458
end T22.Price.Wide
