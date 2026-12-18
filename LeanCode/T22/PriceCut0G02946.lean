import T22.PriceTreeLast

/-! Four degree-four vertices are incompatible with the tightened
contact bound. The two proposed leaf prices are therefore unnecessary. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem cutsG2946 : Trees.Window after_charts after_cuts 2946 2990 :=
  Trees.bypass (k := 2946)
    (Trim.reject_four (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG2946
