import T22.ParamForestLedger
import T22.PriceCut0L0002
import T22.PriceCut0L0003
import T22.PriceCut0L0004
import T22.PriceCut0L0005
import T22.PriceCut0L0006
import T22.PriceCut0L0007
import T22.PriceCut0L0008
import T22.PriceCut0L0009
import T22.PriceCut0L0010
import T22.PriceCut0L0011
import T22.PriceCut0L0012
import T22.PriceCut0L0013
import T22.PriceCut0L0014
import T22.PriceCut0L0015
import T22.PriceCut0L0016
import T22.PriceCut0L0017
import T22.PriceCut0L0018
import T22.PriceCut0L0019
import T22.PriceCut0L0020
import T22.PriceCut0L0021
import T22.PriceCut0L0022
import T22.PriceCut0L0023
import T22.PriceCut0L0024
import T22.PriceCut0L0025

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph265 : Cell.Closed (Census.weak.row 265) Cell.start :=
  Good.done (flag 2 7 (flag 20 21 (flag 10 17 (flag 4 10 Cut0L0002.proved Cut0L0003.proved) (flag 7 15 Cut0L0004.proved (flag 7 14 Cut0L0005.proved (flag 0 4 Cut0L0006.proved Cut0L0007.proved)))) (flag 7 14 Cut0L0008.proved (flag 7 15 Cut0L0009.proved (flag 10 17 (flag 0 4 Cut0L0010.proved Cut0L0011.proved) (flag 6 7 Cut0L0012.proved (flag 1 5 Cut0L0013.proved Cut0L0014.proved)))))) (flag 20 21 (flag 10 17 (flag 7 15 Cut0L0015.proved Cut0L0016.proved) (flag 7 15 Cut0L0017.proved (flag 7 14 Cut0L0018.proved Cut0L0019.proved))) (flag 7 15 Cut0L0020.proved (flag 10 17 (flag 7 14 Cut0L0021.proved Cut0L0022.proved) (flag 7 14 Cut0L0023.proved (flag 6 7 Cut0L0024.proved Cut0L0025.proved))))))

theorem cutsG265 : Window after_charts after_cuts 265 310 :=
  leaf cutsGraph265 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG265
