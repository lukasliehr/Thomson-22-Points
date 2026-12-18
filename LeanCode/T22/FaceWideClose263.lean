import T22.FaceMarkedConclusion
import T22.FaceWideRun263
import T22.RankWideProof263
import T22.RefWideGate0
import T22.MomentWideBound263

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid263 : ∀ j, Piece.costs wideWitness263 j = true := by decide +kernel
private theorem sum263 : Piece.enough book263 job263 wideUnits263 := by unfold Piece.enough;decide +kernel

theorem closed263 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 263) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup263 h
  have f : Forced Y (Census.weak.row 263) wideWord263 := wideForced263
  have hc : Endgame.Holds (Endgame.marking job263.mesh Y) job263.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book263 job263 wideBank263 wideExtra263 wideUnits263 s hc wideRows263
    paid263 sum263 costs263 (scanned book263 job263 allowance263 s wideRows263 (by decide +kernel) scan263)
    (Piece.gate_total job263 rfl rfl s (wideGateNonneg263 s)) rfl
    (wideChecked263 s f) (wideBound263 s)

#print axioms closed263
end T22.Price.Wide
