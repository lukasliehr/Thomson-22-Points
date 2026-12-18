import T22.FaceMarkedConclusion
import T22.FaceWideRun6938
import T22.RankWideProof6938
import T22.RefWideGate7
import T22.MomentWideBound6938

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid6938 : ∀ j, Piece.costs wideWitness6938 j = true := by decide +kernel
private theorem sum6938 : Piece.enough book6938 job6938 wideUnits6938 := by unfold Piece.enough;decide +kernel

theorem closed6938 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 6938) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup6938 h
  have f : Forced Y (Census.weak.row 6938) wideWord6938 := wideForced6938
  have hc : Endgame.Holds (Endgame.marking job6938.mesh Y) job6938.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book6938 job6938 wideBank6938 wideExtra6938 wideUnits6938 s hc wideRows6938
    paid6938 sum6938 costs6938 (Tight.scanned book6938 job6938 allowance6938 s wideRows6938 (by decide +kernel) scan6938)
    (Piece.gate_total job6938 rfl rfl s (wideGateNonneg6938 s)) rfl
    (wideChecked6938 s f) (wideBound6938 s)

#print axioms closed6938
end T22.Price.Wide
