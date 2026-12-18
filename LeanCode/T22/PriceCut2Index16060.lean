import T22.PriceCut2G04067
import T22.PriceCut2G05001
import T22.PriceCut2G05995
import T22.PriceCut2G06601
import T22.PriceCut2G09319
import T22.PriceCut2G10156
import T22.PriceCut2G12261
import T22.PriceCut2G14088
import T22.PriceCut2X15426

namespace T22.Price.Chart.Forest.Ledger
open Stages
theorem slicesThrough16060 : Cap.Window after_deep after_slices 0 16060 :=
  (Cap.append (Cap.append (Cap.append (Cap.older slicesG4067) (Cap.append (Cap.older slicesG5001) (Cap.older slicesG5995))) (Cap.append (Cap.older slicesG6601) (Cap.append (Cap.older slicesG9319) slicesG10156))) (Cap.append (Cap.append slicesG12261 (Cap.append slicesG14088 slicesG15426)) (Cap.append slicesG15588 (Cap.append slicesG15593 slicesG15613))))
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesThrough16060
