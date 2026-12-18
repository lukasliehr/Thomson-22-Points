import T22.FaceMarkedConclusion
import T22.FaceWideRun7053
import T22.RankWideProof7053
import T22.RefWideGate7
import T22.MomentWideBound7053

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid7053 : ∀ j, Piece.costs wideWitness7053 j = true := by decide +kernel
private theorem sum7053 : Piece.enough book7053 job7053 wideUnits7053 := by unfold Piece.enough;decide +kernel

theorem closed7053 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 7053) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup7053 h
  have f : Forced Y (Census.weak.row 7053) wideWord7053 := wideForced7053
  have hc : Endgame.Holds (Endgame.marking job7053.mesh Y) job7053.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book7053 job7053 wideBank7053 wideExtra7053 wideUnits7053 s hc wideRows7053
    paid7053 sum7053 costs7053 (Tight.scanned book7053 job7053 allowance7053 s wideRows7053 (by decide +kernel) scan7053)
    (Piece.gate_total job7053 rfl rfl s (wideGateNonneg7053 s)) rfl
    (wideChecked7053 s f) (wideBound7053 s)

#print axioms closed7053
end T22.Price.Wide
