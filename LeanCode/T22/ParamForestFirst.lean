import T22.ParamForestLedger
import T22.ParamFCase0_0000
import T22.ParamFCase0_0001

/-! First cut-tree closure. The unordered edge 14,15 is either
present or absent in the marking. Both children have been checked. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages

theorem graph256 : Cell.Closed (Census.weak.row 256) Cell.start :=
  Good.done (flag 14 15 FCase0_0000.proved FCase0_0001.proved)

theorem first : Window after_charts after_cuts 0 265 :=
  leaf graph256 (by decide +kernel)

theorem cuts265 (h : From after_charts after_cuts 265) :
    ChartPass after_charts after_cuts := close first h

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.graph256
#print axioms T22.Price.Chart.Forest.Ledger.cuts265
