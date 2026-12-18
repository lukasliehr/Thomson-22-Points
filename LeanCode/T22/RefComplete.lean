import T22.RefAllPairs
import T22.RefCovered
import T22.RefMatched
import T22.ReferenceCase

/-! C05. All 231 pairs and 1,540 triples of the labelled comparison.
The implementation checks 887 distinct packed triple expressions and
transports the result only after comparing all ordered inputs. -/
namespace T22.Reference

theorem comparison_closed {s : ℝ} {Y : Config}
    (hs : s ∈ Set.Icc s₀ (s₀ + 1 / 10^104)) (ha : admissible Y) (hy : Domain Y) :
    Local.Comparison (P s) Y :=
  Labelled.Fold.comparison_of_run Labelled.Unordered.all_pairs Labelled.Fold.covered hs ha hy

theorem penalty_claim : Census.PenaltyClaim :=
  fun _ c _ a d => comparison_closed c.narrow a d

end T22.Reference
