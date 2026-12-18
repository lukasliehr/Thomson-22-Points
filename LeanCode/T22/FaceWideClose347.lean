import T22.FaceMarkedConclusion
import T22.FaceWideRun347
import T22.RankWideProof347
import T22.RefWideGate1
import T22.MomentWideBound347

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid347 : ∀ j, Piece.costs wideWitness347 j = true := by decide +kernel
private theorem sum347 : Piece.enough book347 job347 wideUnits347 := by unfold Piece.enough;decide +kernel

theorem closed347 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 347) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup347 h
  have f : Forced Y (Census.weak.row 347) wideWord347 := wideForced347
  have hc : Endgame.Holds (Endgame.marking job347.mesh Y) job347.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book347 job347 wideBank347 wideExtra347 wideUnits347 s hc wideRows347
    paid347 sum347 costs347 (Tight.scanned book347 job347 allowance347 s wideRows347 (by decide +kernel) scan347)
    (Piece.gate_total job347 rfl rfl s (wideGateNonneg347 s)) rfl
    (wideChecked347 s f) (wideBound347 s)

#print axioms closed347
end T22.Price.Wide
