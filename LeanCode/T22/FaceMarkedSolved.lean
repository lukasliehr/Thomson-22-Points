import T22.MomentCells
import T22.MomentRecipe

/-! Uniform endpoint for a labelled marked proof, prior to any
relabelling used by the cover. -/
namespace T22.Moment.Marked
def Solved {r : Endgame.Row} (a : Interval.Prescription r) : Prop :=
  ∀ {Y : Config}, Context Y (Census.graph r) →
    Endgame.Holds (Endgame.marking r.mesh Y) a.source.rule → ceiling < energy Y
end T22.Moment.Marked
