import T22.ForceReduction
import T22.ForceJoin0
import T22.ForceJoin1
import T22.ForceJoin2
import T22.ForceJoin3

/-! C06. Four two-anchor bounds follow the initial all-pairs minorant. -/
namespace T22.Force

theorem cap {Y : Config} (hy : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) : Cap Y 0.795 :=
  have h0 : Cap Y (43/50) :=
    (show (0.86:ℝ) = 43/50 by norm_num) ▸ (show Cap Y 0.86 from fun _ _ h => initial_cap hy hu h)
  have h1 := lower hy hs hu Sign0.result h0
  have h2 := lower hy hs hu Sign1.result h1
  have h3 := lower hy hs hu Sign2.result h2
  (show (159/200 : ℝ) = 0.795 by norm_num) ▸ lower hy hs hu Sign3.result h3

end T22.Force
#print axioms T22.Force.cap
