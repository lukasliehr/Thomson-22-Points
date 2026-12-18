import T22.PriceCut1G00362
import T22.PriceCut1G01961
import T22.PriceCut1G04003
import T22.PriceCut1G04027
import T22.PriceCut1G04068
import T22.PriceCut1G06484
import T22.PriceCut1G06609
import T22.PriceCut1G06752
import T22.PriceCut1G06765
import T22.PriceCut1G06930
import T22.PriceCut1G07038
import T22.PriceCut1G07972
import T22.PriceCut1G08848
import T22.PriceCut1G09318
import T22.PriceCut1X10281
import T22.PriceCut1X13840
import T22.PriceCut1X15615

namespace T22.Price.Chart.Forest.Ledger
open Stages
theorem deepThrough16060 : Cap.Window after_cuts after_deep 0 16060 :=
  (Cap.append (Cap.append (Cap.append (Cap.append (Cap.older deepG362) (Cap.append (Cap.older deepG1961) (Cap.older deepG4003))) (Cap.append (Cap.older deepG4027) (Cap.append (Cap.older deepG4068) (Cap.base deepG6484)))) (Cap.append (Cap.append (Cap.older deepG6609) (Cap.append (Cap.base deepG6752) (Cap.base deepG6765))) (Cap.append (Cap.append (Cap.older deepG6930) deepG7038) (Cap.append deepG7972 (Cap.base deepG8848))))) (Cap.append (Cap.append (Cap.append deepG9318 (Cap.append (Cap.base deepG10281) deepG10410)) (Cap.append (Cap.append deepG10424 deepG12262) (Cap.append deepG12274 deepG12360))) (Cap.append (Cap.append deepG13840 (Cap.append deepG14067 deepG14121)) (Cap.append (Cap.append deepG15187 deepG15466) (Cap.append deepG15610 deepG15615)))))
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepThrough16060
