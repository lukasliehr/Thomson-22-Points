import T22.FaceMarkedConclusion
import T22.FaceWideRun460
import T22.RankWideProof460
import T22.RefWideGate3
import T22.MomentWideBound460

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid460 : ∀ j, Piece.costs wideWitness460 j = true := by decide +kernel
private theorem sum460 : Piece.enough book460 job460 wideUnits460 := by unfold Piece.enough;decide +kernel

theorem closed460 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 460) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup460 h
  have f : Forced Y (Census.weak.row 460) wideWord460 := wideForced460
  have hc : Endgame.Holds (Endgame.marking job460.mesh Y) job460.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book460 job460 wideBank460 wideExtra460 wideUnits460 s hc wideRows460
    paid460 sum460 costs460 (Tight.scanned book460 job460 allowance460 s wideRows460 (by decide +kernel) scan460)
    (Piece.gate_total job460 rfl rfl s (wideGateNonneg460 s)) rfl
    (wideChecked460 s f) (wideBound460 s)

#print axioms closed460
end T22.Price.Wide
