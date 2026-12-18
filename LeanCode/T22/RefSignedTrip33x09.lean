import T22.RefSignedLinks33

namespace T22.Labelled.Seal
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option Elab.async false
private theorem cell1008 : signed33.pass 20 13 11 = true := by decide +kernel
private theorem cell1009 : signed33.pass 21 13 11 = true := by decide +kernel
private theorem cell1010 : signed33.pass 15 14 11 = true := by decide +kernel
private theorem cell1011 : signed33.pass 16 14 11 = true := by decide +kernel
private theorem cell1012 : signed33.pass 14 11 17 = true := by decide +kernel
private theorem cell1013 : signed33.pass 18 14 11 = true := by decide +kernel
private theorem cell1014 : signed33.pass 19 14 11 = true := by decide +kernel
private theorem cell1015 : signed33.pass 20 14 11 = true := by decide +kernel
private theorem cell1016 : signed33.pass 21 14 11 = true := by decide +kernel
private theorem cell1017 : signed33.pass 15 17 11 = true := by decide +kernel
private theorem cell1018 : signed33.pass 20 15 11 = true := by decide +kernel
private theorem cell1019 : signed33.pass 15 21 11 = true := by decide +kernel
private theorem cell1020 : signed33.pass 16 17 11 = true := by decide +kernel
private theorem cell1021 : signed33.pass 20 16 11 = true := by decide +kernel
private theorem cell1022 : signed33.pass 16 21 11 = true := by decide +kernel
private theorem cell1023 : signed33.pass 19 11 17 = true := by decide +kernel
private theorem cell1024 : signed33.pass 20 11 17 = true := by decide +kernel
private theorem cell1025 : signed33.pass 21 11 17 = true := by decide +kernel
private theorem cell1026 : signed33.pass 20 18 11 = true := by decide +kernel
private theorem cell1027 : signed33.pass 18 21 11 = true := by decide +kernel
private theorem cell1028 : signed33.pass 20 19 11 = true := by decide +kernel
private theorem cell1029 : signed33.pass 19 21 11 = true := by decide +kernel
private theorem cell1030 : signed33.pass 20 21 11 = true := by decide +kernel
private theorem cell1031 : signed33.pass 14 13 12 = true := by decide +kernel
private theorem cell1032 : signed33.pass 13 12 17 = true := by decide +kernel
private theorem cell1033 : signed33.pass 20 13 12 = true := by decide +kernel
private theorem cell1034 : signed33.pass 21 13 12 = true := by decide +kernel
private theorem cell1035 : signed33.pass 15 14 12 = true := by decide +kernel
private theorem cell1036 : signed33.pass 16 14 12 = true := by decide +kernel
private theorem cell1037 : signed33.pass 14 12 17 = true := by decide +kernel
private theorem cell1038 : signed33.pass 18 14 12 = true := by decide +kernel
private theorem cell1039 : signed33.pass 19 14 12 = true := by decide +kernel
private theorem cell1040 : signed33.pass 20 14 12 = true := by decide +kernel
private theorem cell1041 : signed33.pass 21 14 12 = true := by decide +kernel
private theorem cell1042 : signed33.pass 15 17 12 = true := by decide +kernel
private theorem cell1043 : signed33.pass 20 15 12 = true := by decide +kernel
private theorem cell1044 : signed33.pass 15 21 12 = true := by decide +kernel
private theorem cell1045 : signed33.pass 16 17 12 = true := by decide +kernel
private theorem cell1046 : signed33.pass 20 16 12 = true := by decide +kernel
private theorem cell1047 : signed33.pass 16 21 12 = true := by decide +kernel
private theorem cell1048 : signed33.pass 18 12 17 = true := by decide +kernel
private theorem cell1049 : signed33.pass 19 12 17 = true := by decide +kernel
private theorem cell1050 : signed33.pass 20 12 17 = true := by decide +kernel
private theorem cell1051 : signed33.pass 21 12 17 = true := by decide +kernel
private theorem cell1052 : signed33.pass 20 18 12 = true := by decide +kernel
private theorem cell1053 : signed33.pass 18 21 12 = true := by decide +kernel
private theorem cell1054 : signed33.pass 20 19 12 = true := by decide +kernel
private theorem cell1055 : signed33.pass 19 21 12 = true := by decide +kernel
private theorem cell1056 : signed33.pass 20 21 12 = true := by decide +kernel
private theorem cell1057 : signed33.pass 15 14 13 = true := by decide +kernel
private theorem cell1058 : signed33.pass 16 14 13 = true := by decide +kernel
private theorem cell1059 : signed33.pass 14 13 17 = true := by decide +kernel
private theorem cell1060 : signed33.pass 18 14 13 = true := by decide +kernel
private theorem cell1061 : signed33.pass 20 14 13 = true := by decide +kernel
private theorem cell1062 : signed33.pass 21 14 13 = true := by decide +kernel
private theorem cell1063 : signed33.pass 15 17 13 = true := by decide +kernel
private theorem cell1064 : signed33.pass 20 15 13 = true := by decide +kernel
private theorem cell1065 : signed33.pass 15 21 13 = true := by decide +kernel
private theorem cell1066 : signed33.pass 16 17 13 = true := by decide +kernel
private theorem cell1067 : signed33.pass 20 16 13 = true := by decide +kernel
private theorem cell1068 : signed33.pass 16 21 13 = true := by decide +kernel
private theorem cell1069 : signed33.pass 18 13 17 = true := by decide +kernel
private theorem cell1070 : signed33.pass 19 13 17 = true := by decide +kernel
private theorem cell1071 : signed33.pass 20 13 17 = true := by decide +kernel
private theorem cell1072 : signed33.pass 21 13 17 = true := by decide +kernel
private theorem cell1073 : signed33.pass 20 18 13 = true := by decide +kernel
private theorem cell1074 : signed33.pass 18 21 13 = true := by decide +kernel
private theorem cell1075 : signed33.pass 20 19 13 = true := by decide +kernel
private theorem cell1076 : signed33.pass 19 21 13 = true := by decide +kernel
private theorem cell1077 : signed33.pass 20 21 13 = true := by decide +kernel

theorem signed33_9 : entry33.Run signed33 1008 70 :=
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
    · exact cell1024
    · exact cell1025
    · exact cell1026
    · exact cell1027
    · exact cell1028
    · exact cell1029
    · exact cell1030
    · exact cell1031
    · exact cell1032
    · exact cell1033
    · exact cell1034
    · exact cell1035
    · exact cell1036
    · exact cell1037
    · exact cell1038
    · exact cell1039
    · exact cell1040
    · exact cell1041
    · exact cell1042
    · exact cell1043
    · exact cell1044
    · exact cell1045
    · exact cell1046
    · exact cell1047
    · exact cell1048
    · exact cell1049
    · exact cell1050
    · exact cell1051
    · exact cell1052
    · exact cell1053
    · exact cell1054
    · exact cell1055
    · exact cell1056
    · exact cell1057
    · exact cell1058
    · exact cell1059
    · exact cell1060
    · exact cell1061
    · exact cell1062
    · exact cell1063
    · exact cell1064
    · exact cell1065
    · exact cell1066
    · exact cell1067
    · exact cell1068
    · exact cell1069
    · exact cell1070
    · exact cell1071
    · exact cell1072
    · exact cell1073
    · exact cell1074
    · exact cell1075
    · exact cell1076
    · exact cell1077

end T22.Labelled.Seal
