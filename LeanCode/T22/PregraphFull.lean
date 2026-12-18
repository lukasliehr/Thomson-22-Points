import T22.PregraphClose000
import T22.PregraphClose001
import T22.PregraphClose002
import T22.PregraphClose003
import T22.PregraphClose004
import T22.PregraphClose005
import T22.PregraphClose012
import T22.PregraphClose013
import T22.PregraphClose014
import T22.PregraphClose015
import T22.PregraphClose023
import T22.PregraphClose024
import T22.PregraphClose025
import T22.PregraphClose034
import T22.PregraphClose035
import T22.PregraphClose110
import T22.PregraphClose111
import T22.PregraphClose112
import T22.PregraphClose113
import T22.PregraphClose114
import T22.PregraphClose115
import T22.PregraphClose123
import T22.PregraphClose124
import T22.PregraphClose125
import T22.PregraphClose134
import T22.PregraphClose135
import T22.PregraphClose220
import T22.PregraphClose221
import T22.PregraphClose222
import T22.PregraphClose223
import T22.PregraphClose224
import T22.PregraphClose225
import T22.PregraphClose234
import T22.PregraphClose235
import T22.PregraphClose330
import T22.PregraphClose331
import T22.PregraphClose332
import T22.PregraphClose333
import T22.PregraphClose334
import T22.PregraphClose335
import T22.PregraphClose440
import T22.PregraphClose441
import T22.PregraphClose442
import T22.PregraphClose443
import T22.PregraphClose450
import T22.PregraphClose451
import T22.PregraphClose452
import T22.PregraphClose453
import T22.PregraphClose550
import T22.PregraphClose551
import T22.PregraphClose552
import T22.PregraphClose553
import T22.PregraphClose666
import T22.PregraphClose877

/-! The two mesh-edge intervals overlap the nonedge range. Every
ordinary comparison is verified for its exact combination of tags.
Triangular faces use separate angular comparisons. -/
noncomputable section
namespace T22.Pregraph
open Fit
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000

theorem full : fixed.Checked where
  p0 := by
    apply check0
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact V000.good
    · exact V001.good
    · exact V002.good
    · exact V003.good
    · exact (rotate (rotate V001.good))
    · exact (rotate V110.good)
    · exact V012.good
    · exact V013.good
    · exact (rotate (rotate V002.good))
    · exact (rotate (rotate (swap V012.good)))
    · exact (rotate V220.good)
    · exact V023.good
    · exact (rotate (rotate V003.good))
    · exact (rotate (rotate (swap V013.good)))
    · exact (rotate (rotate (swap V023.good)))
    · exact (rotate V330.good)
    · exact (rotate V001.good)
    · exact (rotate (rotate V110.good))
    · exact (swap V012.good)
    · exact (swap V013.good)
    · exact V110.good
    · exact V111.good
    · exact V112.good
    · exact V113.good
    · exact (rotate (rotate V012.good))
    · exact (rotate (rotate V112.good))
    · exact (rotate V221.good)
    · exact V123.good
    · exact (rotate (rotate V013.good))
    · exact (rotate (rotate V113.good))
    · exact (rotate (rotate (swap V123.good)))
    · exact (rotate V331.good)
    · exact (rotate V002.good)
    · exact (rotate V012.good)
    · exact (rotate (rotate V220.good))
    · exact (swap V023.good)
    · exact (rotate (swap V012.good))
    · exact (rotate V112.good)
    · exact (rotate (rotate V221.good))
    · exact (swap V123.good)
    · exact V220.good
    · exact V221.good
    · exact V222.good
    · exact V223.good
    · exact (rotate (rotate V023.good))
    · exact (rotate (rotate V123.good))
    · exact (rotate (rotate V223.good))
    · exact (rotate V332.good)
    · exact (rotate V003.good)
    · exact (rotate V013.good)
    · exact (rotate V023.good)
    · exact (rotate (rotate V330.good))
    · exact (rotate (swap V013.good))
    · exact (rotate V113.good)
    · exact (rotate V123.good)
    · exact (rotate (rotate V331.good))
    · exact (rotate (swap V023.good))
    · exact (rotate (swap V123.good))
    · exact (rotate V223.good)
    · exact (rotate (rotate V332.good))
    · exact V330.good
    · exact V331.good
    · exact V332.good
    · exact V333.good
  p1 := by
    apply check1
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact V004.good
    · exact V005.good
    · exact V014.good
    · exact V015.good
    · exact V024.good
    · exact V025.good
    · exact V034.good
    · exact V035.good
    · exact (swap V014.good)
    · exact (swap V015.good)
    · exact V114.good
    · exact V115.good
    · exact V124.good
    · exact V125.good
    · exact V134.good
    · exact V135.good
    · exact (swap V024.good)
    · exact (swap V025.good)
    · exact (swap V124.good)
    · exact (swap V125.good)
    · exact V224.good
    · exact V225.good
    · exact V234.good
    · exact V235.good
    · exact (swap V034.good)
    · exact (swap V035.good)
    · exact (swap V134.good)
    · exact (swap V135.good)
    · exact (swap V234.good)
    · exact (swap V235.good)
    · exact V334.good
    · exact V335.good
  p2 := by
    apply check2
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact V440.good
    · exact V441.good
    · exact V442.good
    · exact V443.good
    · exact V450.good
    · exact V451.good
    · exact V452.good
    · exact V453.good
    · exact (swap V450.good)
    · exact (swap V451.good)
    · exact (swap V452.good)
    · exact (swap V453.good)
    · exact V550.good
    · exact V551.good
    · exact V552.good
    · exact V553.good
  strong := V666.good
  rim x y z hx weak hy hz := V877.good x y z hx hy hz weak

#print axioms full
end T22.Pregraph
