import T22.FaceMarkedConclusion
import T22.FaceWideRun5994
import T22.RankWideProof5994
import T22.RefWideGate5
import T22.MomentWideBound5994

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5994 : ∀ j, Piece.costs wideWitness5994 j = true := by decide +kernel
private theorem sum5994 : Piece.enough book5994 job5994 wideUnits5994 := by unfold Piece.enough;decide +kernel

theorem closed5994 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5994) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5994 h
  have f : Forced Y (Census.weak.row 5994) wideWord5994 := wideForced5994
  have hc : Endgame.Holds (Endgame.marking job5994.mesh Y) job5994.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5994 job5994 wideBank5994 wideExtra5994 wideUnits5994 s hc wideRows5994
    paid5994 sum5994 costs5994 (Tight.scanned book5994 job5994 allowance5994 s wideRows5994 (by decide +kernel) scan5994)
    (Piece.gate_total job5994 rfl rfl s (wideGateNonneg5994 s)) rfl
    (wideChecked5994 s f) (wideBound5994 s)

#print axioms closed5994
end T22.Price.Wide
