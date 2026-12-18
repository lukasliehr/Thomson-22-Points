import T22.FaceMarkedConclusion
import T22.FaceWideRun261
import T22.RankWideProof261
import T22.RefWideGate1
import T22.MomentWideBound261

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid261 : ∀ j, Piece.costs wideWitness261 j = true := by decide +kernel
private theorem sum261 : Piece.enough book261 job261 wideUnits261 := by unfold Piece.enough;decide +kernel

theorem closed261 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 261) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup261 h
  have f : Forced Y (Census.weak.row 261) wideWord261 := wideForced261
  have hc : Endgame.Holds (Endgame.marking job261.mesh Y) job261.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book261 job261 wideBank261 wideExtra261 wideUnits261 s hc wideRows261
    paid261 sum261 costs261 (Tight.scanned book261 job261 allowance261 s wideRows261 (by decide +kernel) scan261)
    (Piece.gate_total job261 rfl rfl s (wideGateNonneg261 s)) rfl
    (wideChecked261 s f) (wideBound261 s)

#print axioms closed261
end T22.Price.Wide
