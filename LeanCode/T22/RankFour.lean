import T22.RankHeight
import T22.RankIdentity0
import T22.RankIdentity1
import T22.RankIdentity2
import T22.RankIdentity3

/-! Certificate C10. All four boxed polynomial tests, the radial
bounds and their real meanings, with no certificate hypothesis. -/
namespace T22.Census

theorem rank_boxes : Rank.Sides.Checked :=
  ⟨RankBern.Side0.bound, RankBern.Side1.bound, RankBern.Side2.bound, RankBern.Side3.bound⟩

theorem rank_four (Y : Config) (q : ℕ) (hy : State Y q) : Rank.TripleSum.Four q Y :=
  rank_boxes.four hy

theorem rank_spectral {Y : Config} {q : ℕ} (hy : State Y q) (U : ℝ) :
    Rank.Scalar.Spectral Y q U :=
  Rank.TripleSum.spectral hy.minimal.1 (stationary_of_minimizes hy.minimal)
    hy.toValidCounts (rank_four Y q hy) U

theorem scalar_nonpositive {Y : Config} {q : ℕ} (hy : State Y q) : Rank.Scalar.net q ≤ 0 :=
  le_of_not_gt fun h => hy.bound.not_gt <|
    Rank.TripleSum.exclude hy.minimal.1 (stationary_of_minimizes hy.minimal)
      hy.toMesh (rank_four Y q hy) (by norm_num [ceiling]) h

#print axioms rank_four
#print axioms scalar_nonpositive

end T22.Census
