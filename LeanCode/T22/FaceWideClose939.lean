import T22.FaceMarkedConclusion
import T22.FaceWideRun939
import T22.RankWideProof939
import T22.RefWideGate3
import T22.MomentWideBound939

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid939 : ∀ j, Piece.costs wideWitness939 j = true := by decide +kernel
private theorem sum939 : Piece.enough book939 job939 wideUnits939 := by unfold Piece.enough;decide +kernel

theorem closed939 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 939) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup939 h
  have f : Forced Y (Census.weak.row 939) wideWord939 := wideForced939
  have hc : Endgame.Holds (Endgame.marking job939.mesh Y) job939.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book939 job939 wideBank939 wideExtra939 wideUnits939 s hc wideRows939
    paid939 sum939 costs939 (Tight.scanned book939 job939 allowance939 s wideRows939 (by decide +kernel) scan939)
    (Piece.gate_total job939 rfl rfl s (wideGateNonneg939 s)) rfl
    (wideChecked939 s f) (wideBound939 s)

#print axioms closed939
end T22.Price.Wide
