import T22.TightClose000
import T22.TightClose001
import T22.TightClose002
import T22.TightClose003
import T22.TightClose004
import T22.TightClose012
import T22.TightClose013
import T22.TightClose014
import T22.TightClose023
import T22.TightClose024
import T22.TightClose034
import T22.TightClose110
import T22.TightClose111
import T22.TightClose112
import T22.TightClose113
import T22.TightClose114
import T22.TightClose123
import T22.TightClose124
import T22.TightClose134
import T22.TightClose220
import T22.TightClose221
import T22.TightClose222
import T22.TightClose223
import T22.TightClose224
import T22.TightClose234
import T22.TightClose330
import T22.TightClose331
import T22.TightClose332
import T22.TightClose333
import T22.TightClose334
import T22.TightClose440
import T22.TightClose441
import T22.TightClose442
import T22.TightClose443
import T22.TightClose444

/-! The signed angular comparison and all subinterval transforms
close the higher-order count row. Every threshold is included. -/
noncomputable section
namespace T22.TightCnt.Fit
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem allChecked : tuned.Checked := by
  apply collect
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact V000.good
  · exact V001.good
  · exact V002.good
  · exact V003.good
  · exact V004.good
  · exact (rotate (rotate V001.good))
  · exact (rotate V110.good)
  · exact V012.good
  · exact V013.good
  · exact V014.good
  · exact (rotate (rotate V002.good))
  · exact (swap (rotate V012.good))
  · exact (rotate V220.good)
  · exact V023.good
  · exact V024.good
  · exact (rotate (rotate V003.good))
  · exact (swap (rotate V013.good))
  · exact (swap (rotate V023.good))
  · exact (rotate V330.good)
  · exact V034.good
  · exact (rotate (rotate V004.good))
  · exact (swap (rotate V014.good))
  · exact (swap (rotate V024.good))
  · exact (swap (rotate V034.good))
  · exact (rotate V440.good)
  · exact (rotate V001.good)
  · exact (rotate (rotate V110.good))
  · exact (swap V012.good)
  · exact (swap V013.good)
  · exact (swap V014.good)
  · exact V110.good
  · exact V111.good
  · exact V112.good
  · exact V113.good
  · exact V114.good
  · exact (rotate (rotate V012.good))
  · exact (rotate (rotate V112.good))
  · exact (rotate V221.good)
  · exact V123.good
  · exact V124.good
  · exact (rotate (rotate V013.good))
  · exact (rotate (rotate V113.good))
  · exact (swap (rotate V123.good))
  · exact (rotate V331.good)
  · exact V134.good
  · exact (rotate (rotate V014.good))
  · exact (rotate (rotate V114.good))
  · exact (swap (rotate V124.good))
  · exact (swap (rotate V134.good))
  · exact (rotate V441.good)
  · exact (rotate V002.good)
  · exact (rotate V012.good)
  · exact (rotate (rotate V220.good))
  · exact (swap V023.good)
  · exact (swap V024.good)
  · exact (rotate (swap V012.good))
  · exact (rotate V112.good)
  · exact (rotate (rotate V221.good))
  · exact (swap V123.good)
  · exact (swap V124.good)
  · exact V220.good
  · exact V221.good
  · exact V222.good
  · exact V223.good
  · exact V224.good
  · exact (rotate (rotate V023.good))
  · exact (rotate (rotate V123.good))
  · exact (rotate (rotate V223.good))
  · exact (rotate V332.good)
  · exact V234.good
  · exact (rotate (rotate V024.good))
  · exact (rotate (rotate V124.good))
  · exact (rotate (rotate V224.good))
  · exact (swap (rotate V234.good))
  · exact (rotate V442.good)
  · exact (rotate V003.good)
  · exact (rotate V013.good)
  · exact (rotate V023.good)
  · exact (rotate (rotate V330.good))
  · exact (swap V034.good)
  · exact (rotate (swap V013.good))
  · exact (rotate V113.good)
  · exact (rotate V123.good)
  · exact (rotate (rotate V331.good))
  · exact (swap V134.good)
  · exact (rotate (swap V023.good))
  · exact (rotate (swap V123.good))
  · exact (rotate V223.good)
  · exact (rotate (rotate V332.good))
  · exact (swap V234.good)
  · exact V330.good
  · exact V331.good
  · exact V332.good
  · exact V333.good
  · exact V334.good
  · exact (rotate (rotate V034.good))
  · exact (rotate (rotate V134.good))
  · exact (rotate (rotate V234.good))
  · exact (rotate (rotate V334.good))
  · exact (rotate V443.good)
  · exact (rotate V004.good)
  · exact (rotate V014.good)
  · exact (rotate V024.good)
  · exact (rotate V034.good)
  · exact (rotate (rotate V440.good))
  · exact (rotate (swap V014.good))
  · exact (rotate V114.good)
  · exact (rotate V124.good)
  · exact (rotate V134.good)
  · exact (rotate (rotate V441.good))
  · exact (rotate (swap V024.good))
  · exact (rotate (swap V124.good))
  · exact (rotate V224.good)
  · exact (rotate V234.good)
  · exact (rotate (rotate V442.good))
  · exact (rotate (swap V034.good))
  · exact (rotate (swap V134.good))
  · exact (rotate (swap V234.good))
  · exact (rotate V334.good)
  · exact (rotate (rotate V443.good))
  · exact V440.good
  · exact V441.good
  · exact V442.good
  · exact V443.good
  · exact V444.good

#print axioms allChecked
end T22.TightCnt.Fit

namespace T22.Drawing
open DrawingCounts
variable {Y : Config} {T : Atlas} {q : ℕ}

theorem three_contact (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (num : Numerical Y) :
    nDeg Y 4 + nDeg Y 7 ≤ 3 := TightCnt.count TightCnt.Fit.allChecked ha hs hu num

theorem three_le (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (num : Numerical Y) (hc : Certified Y T q) :
    T.fours ≤ 3 :=
  (Tight.mesh_le hc).trans ((Nat.le_add_right _ _).trans (three_contact ha hs hu num))

#print axioms three_contact
#print axioms three_le
end T22.Drawing
