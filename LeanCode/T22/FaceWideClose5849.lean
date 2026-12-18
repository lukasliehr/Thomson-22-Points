import T22.FaceMarkedConclusion
import T22.FaceWideRun5849
import T22.RankWideProof5849
import T22.RefWideGate0
import T22.MomentWideBound5849

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5849 : ∀ j, Piece.costs wideWitness5849 j = true := by decide +kernel
private theorem sum5849 : Piece.enough book5849 job5849 wideUnits5849 := by unfold Piece.enough;decide +kernel

theorem closed5849 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5849) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5849 h
  have f : Forced Y (Census.weak.row 5849) wideWord5849 := wideForced5849
  have hc : Endgame.Holds (Endgame.marking job5849.mesh Y) job5849.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5849 job5849 wideBank5849 wideExtra5849 wideUnits5849 s hc wideRows5849
    paid5849 sum5849 costs5849 (Tight.scanned book5849 job5849 allowance5849 s wideRows5849 (by decide +kernel) scan5849)
    (Piece.gate_total job5849 rfl rfl s (wideGateNonneg5849 s)) rfl
    (wideChecked5849 s f) (wideBound5849 s)

#print axioms closed5849
end T22.Price.Wide
