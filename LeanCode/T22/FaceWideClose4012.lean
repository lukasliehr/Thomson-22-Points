import T22.FaceMarkedConclusion
import T22.FaceWideRun4012
import T22.RankWideProof4012
import T22.RefWideGate4
import T22.MomentWideBound4012

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid4012 : ∀ j, Piece.costs wideWitness4012 j = true := by decide +kernel
private theorem sum4012 : Piece.enough book4012 job4012 wideUnits4012 := by unfold Piece.enough;decide +kernel

theorem closed4012 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 4012) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup4012 h
  have f : Forced Y (Census.weak.row 4012) wideWord4012 := wideForced4012
  have hc : Endgame.Holds (Endgame.marking job4012.mesh Y) job4012.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book4012 job4012 wideBank4012 wideExtra4012 wideUnits4012 s hc wideRows4012
    paid4012 sum4012 costs4012 (Tight.scanned book4012 job4012 allowance4012 s wideRows4012 (by decide +kernel) scan4012)
    (Piece.gate_total job4012 rfl rfl s (wideGateNonneg4012 s)) rfl
    (wideChecked4012 s f) (wideBound4012 s)

#print axioms closed4012
end T22.Price.Wide
