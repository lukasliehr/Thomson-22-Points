import T22.FaceMarkedConclusion
import T22.FaceWideRun7965
import T22.RankWideProof7965
import T22.RefWideGate8
import T22.MomentWideBound7965

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7965 : ∀ j, Piece.costs wideWitness7965 j = true := by decide +kernel
private theorem sum7965 : Piece.enough book7965 job7965 wideUnits7965 := by unfold Piece.enough;decide +kernel

theorem closed7965 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7965) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7965 h
  have f : Forced Y (Census.weak.row 7965) wideWord7965 := wideForced7965
  have hc : Endgame.Holds (Endgame.marking job7965.mesh Y) job7965.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7965 job7965 wideBank7965 wideExtra7965 wideUnits7965 s hc wideRows7965
    paid7965 sum7965 costs7965 (Tight.scanned book7965 job7965 allowance7965 s wideRows7965 (by decide +kernel) scan7965)
    (Piece.gate_total job7965 rfl rfl s (wideGateNonneg7965 s)) rfl
    (wideChecked7965 s f) (wideBound7965 s)

#print axioms closed7965
end T22.Price.Wide
