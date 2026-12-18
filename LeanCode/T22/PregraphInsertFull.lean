import T22.PregraphWeakLift
import T22.PregraphInsertClose000
import T22.PregraphInsertClose001
import T22.PregraphInsertClose002
import T22.PregraphInsertClose003
import T22.PregraphInsertClose004
import T22.PregraphInsertClose005
import T22.PregraphInsertClose012
import T22.PregraphInsertClose013
import T22.PregraphInsertClose014
import T22.PregraphInsertClose015
import T22.PregraphInsertClose023
import T22.PregraphInsertClose024
import T22.PregraphInsertClose025
import T22.PregraphInsertClose034
import T22.PregraphInsertClose035
import T22.PregraphInsertClose110
import T22.PregraphInsertClose111
import T22.PregraphInsertClose112
import T22.PregraphInsertClose113
import T22.PregraphInsertClose114
import T22.PregraphInsertClose115
import T22.PregraphInsertClose123
import T22.PregraphInsertClose124
import T22.PregraphInsertClose125
import T22.PregraphInsertClose134
import T22.PregraphInsertClose135
import T22.PregraphInsertClose220
import T22.PregraphInsertClose221
import T22.PregraphInsertClose222
import T22.PregraphInsertClose223
import T22.PregraphInsertClose224
import T22.PregraphInsertClose225
import T22.PregraphInsertClose234
import T22.PregraphInsertClose235
import T22.PregraphInsertClose330
import T22.PregraphInsertClose331
import T22.PregraphInsertClose332
import T22.PregraphInsertClose333
import T22.PregraphInsertClose334
import T22.PregraphInsertClose335
import T22.PregraphInsertClose440
import T22.PregraphInsertClose441
import T22.PregraphInsertClose442
import T22.PregraphInsertClose443
import T22.PregraphInsertClose450
import T22.PregraphInsertClose451
import T22.PregraphInsertClose452
import T22.PregraphInsertClose453
import T22.PregraphInsertClose550
import T22.PregraphInsertClose551
import T22.PregraphInsertClose552
import T22.PregraphInsertClose553
import T22.PregraphInsertClose666
import T22.PregraphInsertClose877

/-! The two mesh-edge intervals overlap the nonedge range. Every
ordinary comparison is verified for its exact combination of tags.
Triangular faces use separate angular comparisons. -/
noncomputable section
namespace T22.Pregraph.Insert
open Fit
open T22.Pregraph
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000

theorem levy : rowInsert.Levy levyInsert :=
  fun x y z hx hw hy hz => V877.good x y z hx hy hz hw

theorem full : rowInsert.Checked where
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
  rim x y z hx hw hy hz hd :=
    have hp : 0 ≤ scale levyInsert := by unfold scale; positivity
    hp.trans (levy x y z hx hw hy hz hd)

#print axioms levy

#print axioms full
end T22.Pregraph.Insert
