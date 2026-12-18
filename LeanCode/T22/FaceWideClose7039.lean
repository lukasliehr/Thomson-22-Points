import T22.FaceMarkedConclusion
import T22.FaceWideRun7039
import T22.RankWideProof7039
import T22.RefWideGate7
import T22.MomentWideBound7039

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7039 : ∀ j, Piece.costs wideWitness7039 j = true := by decide +kernel
private theorem sum7039 : Piece.enough book7039 job7039 wideUnits7039 := by unfold Piece.enough;decide +kernel

theorem closed7039 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7039) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7039 h
  have f : Forced Y (Census.weak.row 7039) wideWord7039 := wideForced7039
  have hc : Endgame.Holds (Endgame.marking job7039.mesh Y) job7039.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7039 job7039 wideBank7039 wideExtra7039 wideUnits7039 s hc wideRows7039
    paid7039 sum7039 costs7039 (Tight.scanned book7039 job7039 allowance7039 s wideRows7039 (by decide +kernel) scan7039)
    (Piece.gate_total job7039 rfl rfl s (wideGateNonneg7039 s)) rfl
    (wideChecked7039 s f) (wideBound7039 s)

#print axioms closed7039
end T22.Price.Wide
