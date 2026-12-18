import T22.RefSignedLinks14

namespace T22.Labelled.Seal
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option Elab.async false
private theorem cell1008 : signed14.pass 14 20 18 = true := by decide +kernel
private theorem cell1009 : signed14.pass 14 21 18 = true := by decide +kernel
private theorem cell1010 : signed14.pass 15 16 18 = true := by decide +kernel
private theorem cell1011 : signed14.pass 15 17 18 = true := by decide +kernel
private theorem cell1012 : signed14.pass 15 19 18 = true := by decide +kernel
private theorem cell1013 : signed14.pass 15 20 18 = true := by decide +kernel
private theorem cell1014 : signed14.pass 15 21 18 = true := by decide +kernel
private theorem cell1015 : signed14.pass 16 17 18 = true := by decide +kernel
private theorem cell1016 : signed14.pass 16 19 18 = true := by decide +kernel
private theorem cell1017 : signed14.pass 16 20 18 = true := by decide +kernel
private theorem cell1018 : signed14.pass 16 21 18 = true := by decide +kernel
private theorem cell1019 : signed14.pass 20 17 18 = true := by decide +kernel
private theorem cell1020 : signed14.pass 21 17 18 = true := by decide +kernel
private theorem cell1021 : signed14.pass 20 19 18 = true := by decide +kernel
private theorem cell1022 : signed14.pass 21 19 18 = true := by decide +kernel
private theorem cell1023 : signed14.pass 20 21 18 = true := by decide +kernel

theorem signed14_9 : entry14.Run signed14 1008 16 :=
  fun k => by
    fin_cases k
    · exact cell1008
    · exact cell1009
    · exact cell1010
    · exact cell1011
    · exact cell1012
    · exact cell1013
    · exact cell1014
    · exact cell1015
    · exact cell1016
    · exact cell1017
    · exact cell1018
    · exact cell1019
    · exact cell1020
    · exact cell1021
    · exact cell1022
    · exact cell1023

end T22.Labelled.Seal
