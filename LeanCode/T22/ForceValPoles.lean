import T22.ForceValDomains
import T22.ForceValHigh
import T22.ForceValLow

namespace T22.ForceVal
open Rank.TripleSum DrawingCounts

theorem poles {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (hc : cap Y) : PoleTests Y where
  low o A ho hd ht :=
    let h := conj Y (order o A)
    let ha' := admissible_congruent h ha
    let hc' := cap_sorted hc o A
    low_score.trans_le
      ((low.energy_le (sortY Y o A) low_valid Data.low_balance ha'
        (stationarity hs (order o A)) (low_domain ha' hc' (low_sort ho hd ht))
        (low.no_charge _ rfl) hc').trans_eq (energy_congruent h))
  high o A ho hd ht :=
    let h := conj Y (order o A)
    let ha' := admissible_congruent h ha
    let hc' := cap_sorted hc o A
    high_score.trans_le
      ((high.energy_le (sortY Y o A) high_valid Data.high_balance ha'
        (stationarity hs (order o A)) (high_domain ha' hc' (high_sort ho hd ht))
        (high.no_charge _ rfl) hc').trans_eq (energy_congruent h))

end T22.ForceVal

namespace T22.Force
theorem poles {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) : DrawingCounts.PoleTests Y :=
  ForceVal.poles ha hs (fun i j hij => (cap ha hs hu i j hij).le)
end T22.Force
#print axioms T22.Force.poles
