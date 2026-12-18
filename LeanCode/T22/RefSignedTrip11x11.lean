import T22.RefSignedLinks11

namespace T22.Labelled.Seal
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option Elab.async false
private theorem cell1232 : signed11.pass 17 21 20 = true := by decide +kernel
private theorem cell1233 : signed11.pass 18 19 21 = true := by decide +kernel
private theorem cell1234 : signed11.pass 19 20 21 = true := by decide +kernel

theorem signed11_11 : entry11.Run signed11 1232 3 :=
  fun k => by
    fin_cases k
    · exact cell1232
    · exact cell1233
    · exact cell1234

end T22.Labelled.Seal
