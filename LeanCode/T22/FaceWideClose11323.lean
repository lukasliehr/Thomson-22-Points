import T22.FaceMarkedConclusion
import T22.FaceWideRun11323
import T22.RankWideProof11323
import T22.RefWideGate10
import T22.MomentWideBound11323

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid11323 : ∀ j, Piece.costs wideWitness11323 j = true := by decide +kernel
private theorem sum11323 : Piece.enough book11323 job11323 wideUnits11323 := by unfold Piece.enough;decide +kernel

theorem closed11323 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 11323) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup11323 h
  have f : Forced Y (Census.weak.row 11323) wideWord11323 := wideForced11323
  have hc : Endgame.Holds (Endgame.marking job11323.mesh Y) job11323.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book11323 job11323 wideBank11323 wideExtra11323 wideUnits11323 s hc wideRows11323
    paid11323 sum11323 costs11323 (Tight.scanned book11323 job11323 allowance11323 s wideRows11323 (by decide +kernel) scan11323)
    (Piece.gate_total job11323 rfl rfl s (wideGateNonneg11323 s)) rfl
    (wideChecked11323 s f) (wideBound11323 s)

#print axioms closed11323
end T22.Price.Wide
