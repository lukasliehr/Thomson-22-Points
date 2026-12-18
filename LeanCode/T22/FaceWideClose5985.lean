import T22.FaceMarkedConclusion
import T22.FaceWideRun5985
import T22.RankWideProof5985
import T22.RefWideGate5
import T22.MomentWideBound5985

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5985 : ∀ j, Piece.costs wideWitness5985 j = true := by decide +kernel
private theorem sum5985 : Piece.enough book5985 job5985 wideUnits5985 := by unfold Piece.enough;decide +kernel

theorem closed5985 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5985) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5985 h
  have f : Forced Y (Census.weak.row 5985) wideWord5985 := wideForced5985
  have hc : Endgame.Holds (Endgame.marking job5985.mesh Y) job5985.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5985 job5985 wideBank5985 wideExtra5985 wideUnits5985 s hc wideRows5985
    paid5985 sum5985 costs5985 (Tight.scanned book5985 job5985 allowance5985 s wideRows5985 (by decide +kernel) scan5985)
    (Piece.gate_total job5985 rfl rfl s (wideGateNonneg5985 s)) rfl
    (wideChecked5985 s f) (wideBound5985 s)

#print axioms closed5985
end T22.Price.Wide
