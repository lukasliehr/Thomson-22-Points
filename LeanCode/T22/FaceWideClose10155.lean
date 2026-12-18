import T22.FaceMarkedConclusion
import T22.FaceWideRun10155
import T22.RankWideProof10155
import T22.RefWideGate9
import T22.MomentWideBound10155

namespace T22.Price.Wide
open T22.Moment.Interval Moment.MarkCharge
open Labelled.Seal Labelled.Seal.Marked Labelled.Seal.Marked.Band

set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private theorem paid10155 : ∀ j, Piece.costs wideWitness10155 j = true := by decide +kernel
private theorem sum10155 : Piece.enough book10155 job10155 wideUnits10155 := by unfold Piece.enough;decide +kernel

theorem closed10155 : ∀ Y, Moment.Marked.Context Y (Census.weak.row 10155) → ceiling < energy Y := by
  intro Y h
  have s := wideSetup10155 h
  have f : Forced Y (Census.weak.row 10155) wideWord10155 := wideForced10155
  have hc : Endgame.Holds (Endgame.marking job10155.mesh Y) job10155.rule := by
    change Endgame.Holds _ ⟨[],[],[],0⟩
    simp [Endgame.Holds]
  exact Piece.conclude book10155 job10155 wideBank10155 wideExtra10155 wideUnits10155 s hc wideRows10155
    paid10155 sum10155 costs10155 (Tight.scanned book10155 job10155 allowance10155 s wideRows10155 (by decide +kernel) scan10155)
    (Piece.gate_total job10155 rfl rfl s (wideGateNonneg10155 s)) rfl
    (wideChecked10155 s f) (wideBound10155 s)

#print axioms closed10155
end T22.Price.Wide
