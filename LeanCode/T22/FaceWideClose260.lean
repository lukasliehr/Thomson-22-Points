import T22.FaceMarkedConclusion
import T22.FaceWideRun260
import T22.RankWideProof260
import T22.RefWideGate0
import T22.MomentWideBound260

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid260 : ∀ j, Piece.costs wideWitness260 j = true := by decide +kernel
private theorem sum260 : Piece.enough book260 job260 wideUnits260 := by unfold Piece.enough;decide +kernel

theorem closed260 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 260) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup260 h
  have f : Forced Y (Census.weak.row 260) wideWord260 := wideForced260
  have hc : Endgame.Holds (Endgame.marking job260.mesh Y) job260.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book260 job260 wideBank260 wideExtra260 wideUnits260 s hc wideRows260
    paid260 sum260 costs260 (Tight.scanned book260 job260 allowance260 s wideRows260 (by decide +kernel) scan260)
    (Piece.gate_total job260 rfl rfl s (wideGateNonneg260 s)) rfl
    (wideChecked260 s f) (wideBound260 s)

#print axioms closed260
end T22.Price.Wide
