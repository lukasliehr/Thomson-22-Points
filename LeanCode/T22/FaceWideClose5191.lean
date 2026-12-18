import T22.FaceMarkedConclusion
import T22.FaceWideRun5191
import T22.RankWideProof5191
import T22.RefWideGate5
import T22.MomentWideBound5191

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid5191 : ∀ j, Piece.costs wideWitness5191 j = true := by decide +kernel
private theorem sum5191 : Piece.enough book5191 job5191 wideUnits5191 := by unfold Piece.enough;decide +kernel

theorem closed5191 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 5191) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup5191 h
  have f : Forced Y (Census.weak.row 5191) wideWord5191 := wideForced5191
  have hc : Endgame.Holds (Endgame.marking job5191.mesh Y) job5191.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book5191 job5191 wideBank5191 wideExtra5191 wideUnits5191 s hc wideRows5191
    paid5191 sum5191 costs5191 (Tight.scanned book5191 job5191 allowance5191 s wideRows5191 (by decide +kernel) scan5191)
    (Piece.gate_total job5191 rfl rfl s (wideGateNonneg5191 s)) rfl
    (wideChecked5191 s f) (wideBound5191 s)

#print axioms closed5191
end T22.Price.Wide
