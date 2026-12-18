import T22.FaceMarkedConclusion
import T22.FaceWideRun5163
import T22.RankWideProof5163
import T22.RefWideGate4
import T22.MomentWideBound5163

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5163 : ∀ j, Piece.costs wideWitness5163 j = true := by decide +kernel
private theorem sum5163 : Piece.enough book5163 job5163 wideUnits5163 := by unfold Piece.enough;decide +kernel

theorem closed5163 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5163) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5163 h
  have f : Forced Y (Census.weak.row 5163) wideWord5163 := wideForced5163
  have hc : Endgame.Holds (Endgame.marking job5163.mesh Y) job5163.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5163 job5163 wideBank5163 wideExtra5163 wideUnits5163 s hc wideRows5163
    paid5163 sum5163 costs5163 (Tight.scanned book5163 job5163 allowance5163 s wideRows5163 (by decide +kernel) scan5163)
    (Piece.gate_total job5163 rfl rfl s (wideGateNonneg5163 s)) rfl
    (wideChecked5163 s f) (wideBound5163 s)

#print axioms closed5163
end T22.Price.Wide
