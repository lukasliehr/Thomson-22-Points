import T22.FaceMarkedConclusion
import T22.FaceWideRun5002
import T22.RankWideProof5002
import T22.RefWideGate4
import T22.MomentWideBound5002

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5002 : ∀ j, Piece.costs wideWitness5002 j = true := by decide +kernel
private theorem sum5002 : Piece.enough book5002 job5002 wideUnits5002 := by unfold Piece.enough;decide +kernel

theorem closed5002 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5002) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5002 h
  have f : Forced Y (Census.weak.row 5002) wideWord5002 := wideForced5002
  have hc : Endgame.Holds (Endgame.marking job5002.mesh Y) job5002.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5002 job5002 wideBank5002 wideExtra5002 wideUnits5002 s hc wideRows5002
    paid5002 sum5002 costs5002 (Tight.scanned book5002 job5002 allowance5002 s wideRows5002 (by decide +kernel) scan5002)
    (Piece.gate_total job5002 rfl rfl s (wideGateNonneg5002 s)) rfl
    (wideChecked5002 s f) (wideBound5002 s)

#print axioms closed5002
end T22.Price.Wide
