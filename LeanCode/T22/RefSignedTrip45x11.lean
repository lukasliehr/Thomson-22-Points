import T22.RefSignedLinks45

namespace T22.Labelled.Seal
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option Elab.async false
private theorem cell1232 : signed45.pass 18 19 20 = true := by decide +kernel
private theorem cell1233 : signed45.pass 18 21 20 = true := by decide +kernel

theorem signed45_11 : entry45.Run signed45 1232 2 :=
  fun k => by
    fin_cases k
    · exact cell1232
    · exact cell1233

end T22.Labelled.Seal
