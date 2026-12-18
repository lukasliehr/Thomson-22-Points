import T22.FaceMarkedConclusion
import T22.FaceWideRun5993
import T22.RankWideProof5993
import T22.RefWideGate5
import T22.MomentWideBound5993

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5993 : ∀ j, Piece.costs wideWitness5993 j = true := by decide +kernel
private theorem sum5993 : Piece.enough book5993 job5993 wideUnits5993 := by unfold Piece.enough;decide +kernel

theorem closed5993 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5993) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5993 h
  have f : Forced Y (Census.weak.row 5993) wideWord5993 := wideForced5993
  have hc : Endgame.Holds (Endgame.marking job5993.mesh Y) job5993.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5993 job5993 wideBank5993 wideExtra5993 wideUnits5993 s hc wideRows5993
    paid5993 sum5993 costs5993 (Tight.scanned book5993 job5993 allowance5993 s wideRows5993 (by decide +kernel) scan5993)
    (Piece.gate_total job5993 rfl rfl s (wideGateNonneg5993 s)) rfl
    (wideChecked5993 s f) (wideBound5993 s)

#print axioms closed5993
end T22.Price.Wide
