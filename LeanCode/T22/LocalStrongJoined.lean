import T22.LocalStrongZone000
import T22.LocalStrongZone001
import T22.LocalStrongZone002
import T22.LocalStrongZone003
import T22.LocalStrongZone004
import T22.LocalStrongZone005
import T22.LocalStrongZone006
import T22.LocalStrongZone007
import T22.LocalStrongZone008
import T22.LocalStrongZone009
import T22.LocalStrongZone010
import T22.LocalStrongZone011
import T22.LocalStrongZone012
import T22.LocalStrongZone013
import T22.LocalStrongZone014
import T22.LocalStrongZone015
import T22.LocalStrongZone016
import T22.LocalStrongZone017
import T22.LocalStrongZone018
import T22.LocalStrongZone019
import T22.LocalStrongZone020
import T22.LocalStrongZone021
import T22.LocalStrongZone022
import T22.LocalStrongZone023
import T22.LocalStrongZone024
import T22.LocalStrongZone025
import T22.LocalStrongZone026
import T22.LocalStrongZone027
import T22.LocalStrongZone028
import T22.LocalStrongZone029
import T22.LocalStrongZone030
import T22.LocalStrongZone031
import T22.LocalStrongZone032
import T22.LocalStrongZone033
import T22.LocalStrongZone034
import T22.LocalStrongZone035
import T22.LocalStrongZone036
import T22.LocalStrongZone037
import T22.LocalStrongZone038
import T22.LocalStrongZone039
import T22.LocalStrongZone040
import T22.LocalStrongZone041
import T22.LocalStrongZone042
import T22.LocalStrongZone043
import T22.LocalStrongZone044
import T22.LocalStrongZone045
import T22.LocalStrongZone046
import T22.LocalStrongZone047
import T22.LocalStrongZone048
import T22.LocalStrongZone049
import T22.LocalStrongZone050
import T22.LocalStrongZone051
import T22.LocalStrongZone052
import T22.LocalStrongZone053
import T22.LocalStrongZone054
import T22.LocalStrongZone055
import T22.LocalStrongZone056
import T22.LocalStrongZone057
import T22.LocalStrongZone058
import T22.LocalStrongZone059
import T22.LocalStrongZone060
import T22.LocalStrongZone061
import T22.LocalStrongZone062
import T22.LocalStrongZone063
import T22.LocalStrongZone064
import T22.LocalStrongZone065
import T22.LocalStrongZone066
import T22.LocalStrongZone067
import T22.LocalStrongZone068
import T22.LocalStrongZone069
import T22.LocalStrongZone070
import T22.LocalStrongZone071
import T22.LocalStrongZone072
import T22.LocalStrongZone073
import T22.LocalStrongZone074
import T22.LocalStrongZone075
import T22.LocalStrongZone076
import T22.LocalStrongZone077
import T22.LocalStrongZone078
import T22.LocalStrongZone079
import T22.LocalStrongZone080
import T22.LocalStrongZone081
import T22.LocalStrongZone082
import T22.LocalStrongZone083
import T22.LocalStrongZone084
import T22.LocalStrongZone085
import T22.LocalStrongZone086
import T22.LocalStrongZone087
import T22.LocalStrongZone088
import T22.LocalStrongZone089
import T22.LocalStrongZone090
import T22.LocalStrongZone091
import T22.LocalStrongZone092
import T22.LocalStrongZone093
import T22.LocalStrongZone094
import T22.LocalStrongZone095

namespace T22.Strong.Run
theorem join_1_3 : Proved 250 378 := combine (i := 250) (n := 250) (k := 128) okZone001 okZone002
theorem join_0_3 : Proved 0 628 := combine (i := 0) (n := 250) (k := 378) okZone000 join_1_3
theorem join_4_6 : Proved 758 382 := combine (i := 758) (n := 132) (k := 250) okZone004 okZone005
theorem join_3_6 : Proved 628 512 := combine (i := 628) (n := 130) (k := 382) okZone003 join_4_6
theorem join_0_6 : Proved 0 1140 := combine (i := 0) (n := 628) (k := 512) join_0_3 join_3_6
theorem join_7_9 : Proved 1390 500 := combine (i := 1390) (n := 250) (k := 250) okZone007 okZone008
theorem join_6_9 : Proved 1140 750 := combine (i := 1140) (n := 250) (k := 500) okZone006 join_7_9
theorem join_10_12 : Proved 2140 500 := combine (i := 2140) (n := 250) (k := 250) okZone010 okZone011
theorem join_9_12 : Proved 1890 750 := combine (i := 1890) (n := 250) (k := 500) okZone009 join_10_12
theorem join_6_12 : Proved 1140 1500 := combine (i := 1140) (n := 750) (k := 750) join_6_9 join_9_12
theorem join_0_12 : Proved 0 2640 := combine (i := 0) (n := 1140) (k := 1500) join_0_6 join_6_12
theorem join_13_15 : Proved 2890 252 := combine (i := 2890) (n := 127) (k := 125) okZone013 okZone014
theorem join_12_15 : Proved 2640 502 := combine (i := 2640) (n := 250) (k := 252) okZone012 join_13_15
theorem join_16_18 : Proved 3392 375 := combine (i := 3392) (n := 250) (k := 125) okZone016 okZone017
theorem join_15_18 : Proved 3142 625 := combine (i := 3142) (n := 250) (k := 375) okZone015 join_16_18
theorem join_12_18 : Proved 2640 1127 := combine (i := 2640) (n := 502) (k := 625) join_12_15 join_15_18
theorem join_19_21 : Proved 3893 500 := combine (i := 3893) (n := 250) (k := 250) okZone019 okZone020
theorem join_18_21 : Proved 3767 626 := combine (i := 3767) (n := 126) (k := 500) okZone018 join_19_21
theorem join_22_24 : Proved 4643 500 := combine (i := 4643) (n := 250) (k := 250) okZone022 okZone023
theorem join_21_24 : Proved 4393 750 := combine (i := 4393) (n := 250) (k := 500) okZone021 join_22_24
theorem join_18_24 : Proved 3767 1376 := combine (i := 3767) (n := 626) (k := 750) join_18_21 join_21_24
theorem join_12_24 : Proved 2640 2503 := combine (i := 2640) (n := 1127) (k := 1376) join_12_18 join_18_24
theorem join_0_24 : Proved 0 5143 := combine (i := 0) (n := 2640) (k := 2503) join_0_12 join_12_24
theorem join_25_27 : Proved 5393 250 := combine (i := 5393) (n := 125) (k := 125) okZone025 okZone026
theorem join_24_27 : Proved 5143 500 := combine (i := 5143) (n := 250) (k := 250) okZone024 join_25_27
theorem join_28_30 : Proved 5893 500 := combine (i := 5893) (n := 250) (k := 250) okZone028 okZone029
theorem join_27_30 : Proved 5643 750 := combine (i := 5643) (n := 250) (k := 500) okZone027 join_28_30
theorem join_24_30 : Proved 5143 1250 := combine (i := 5143) (n := 500) (k := 750) join_24_27 join_27_30
theorem join_31_33 : Proved 6643 381 := combine (i := 6643) (n := 250) (k := 131) okZone031 okZone032
theorem join_30_33 : Proved 6393 631 := combine (i := 6393) (n := 250) (k := 381) okZone030 join_31_33
theorem join_34_36 : Proved 7274 500 := combine (i := 7274) (n := 250) (k := 250) okZone034 okZone035
theorem join_33_36 : Proved 7024 750 := combine (i := 7024) (n := 250) (k := 500) okZone033 join_34_36
theorem join_30_36 : Proved 6393 1381 := combine (i := 6393) (n := 631) (k := 750) join_30_33 join_33_36
theorem join_24_36 : Proved 5143 2631 := combine (i := 5143) (n := 1250) (k := 1381) join_24_30 join_30_36
theorem join_37_39 : Proved 8024 503 := combine (i := 8024) (n := 250) (k := 253) okZone037 okZone038
theorem join_36_39 : Proved 7774 753 := combine (i := 7774) (n := 250) (k := 503) okZone036 join_37_39
theorem join_40_42 : Proved 8777 507 := combine (i := 8777) (n := 250) (k := 257) okZone040 okZone041
theorem join_39_42 : Proved 8527 757 := combine (i := 8527) (n := 250) (k := 507) okZone039 join_40_42
theorem join_36_42 : Proved 7774 1510 := combine (i := 7774) (n := 753) (k := 757) join_36_39 join_39_42
theorem join_43_45 : Proved 9534 257 := combine (i := 9534) (n := 126) (k := 131) okZone043 okZone044
theorem join_42_45 : Proved 9284 507 := combine (i := 9284) (n := 250) (k := 257) okZone042 join_43_45
theorem join_46_48 : Proved 10041 500 := combine (i := 10041) (n := 250) (k := 250) okZone046 okZone047
theorem join_45_48 : Proved 9791 750 := combine (i := 9791) (n := 250) (k := 500) okZone045 join_46_48
theorem join_42_48 : Proved 9284 1257 := combine (i := 9284) (n := 507) (k := 750) join_42_45 join_45_48
theorem join_36_48 : Proved 7774 2767 := combine (i := 7774) (n := 1510) (k := 1257) join_36_42 join_42_48
theorem join_24_48 : Proved 5143 5398 := combine (i := 5143) (n := 2631) (k := 2767) join_24_36 join_36_48
theorem join_0_48 : Proved 0 10541 := combine (i := 0) (n := 5143) (k := 5398) join_0_24 join_24_48
theorem join_49_51 : Proved 10791 500 := combine (i := 10791) (n := 250) (k := 250) okZone049 okZone050
theorem join_48_51 : Proved 10541 750 := combine (i := 10541) (n := 250) (k := 500) okZone048 join_49_51
theorem join_52_54 : Proved 11541 500 := combine (i := 11541) (n := 250) (k := 250) okZone052 okZone053
theorem join_51_54 : Proved 11291 750 := combine (i := 11291) (n := 250) (k := 500) okZone051 join_52_54
theorem join_48_54 : Proved 10541 1500 := combine (i := 10541) (n := 750) (k := 750) join_48_51 join_51_54
theorem join_55_57 : Proved 12291 500 := combine (i := 12291) (n := 250) (k := 250) okZone055 okZone056
theorem join_54_57 : Proved 12041 750 := combine (i := 12041) (n := 250) (k := 500) okZone054 join_55_57
theorem join_58_60 : Proved 13044 500 := combine (i := 13044) (n := 250) (k := 250) okZone058 okZone059
theorem join_57_60 : Proved 12791 753 := combine (i := 12791) (n := 253) (k := 500) okZone057 join_58_60
theorem join_54_60 : Proved 12041 1503 := combine (i := 12041) (n := 750) (k := 753) join_54_57 join_57_60
theorem join_48_60 : Proved 10541 3003 := combine (i := 10541) (n := 1500) (k := 1503) join_48_54 join_54_60
theorem join_61_63 : Proved 13794 503 := combine (i := 13794) (n := 252) (k := 251) okZone061 okZone062
theorem join_60_63 : Proved 13544 753 := combine (i := 13544) (n := 250) (k := 503) okZone060 join_61_63
theorem join_64_66 : Proved 14422 500 := combine (i := 14422) (n := 250) (k := 250) okZone064 okZone065
theorem join_63_66 : Proved 14297 625 := combine (i := 14297) (n := 125) (k := 500) okZone063 join_64_66
theorem join_60_66 : Proved 13544 1378 := combine (i := 13544) (n := 753) (k := 625) join_60_63 join_63_66
theorem join_67_69 : Proved 15172 501 := combine (i := 15172) (n := 250) (k := 251) okZone067 okZone068
theorem join_66_69 : Proved 14922 751 := combine (i := 14922) (n := 250) (k := 501) okZone066 join_67_69
theorem join_70_72 : Proved 15923 500 := combine (i := 15923) (n := 250) (k := 250) okZone070 okZone071
theorem join_69_72 : Proved 15673 750 := combine (i := 15673) (n := 250) (k := 500) okZone069 join_70_72
theorem join_66_72 : Proved 14922 1501 := combine (i := 14922) (n := 751) (k := 750) join_66_69 join_69_72
theorem join_60_72 : Proved 13544 2879 := combine (i := 13544) (n := 1378) (k := 1501) join_60_66 join_66_72
theorem join_48_72 : Proved 10541 5882 := combine (i := 10541) (n := 3003) (k := 2879) join_48_60 join_60_72
theorem join_73_75 : Proved 16675 506 := combine (i := 16675) (n := 256) (k := 250) okZone073 okZone074
theorem join_72_75 : Proved 16423 758 := combine (i := 16423) (n := 252) (k := 506) okZone072 join_73_75
theorem join_76_78 : Proved 17431 500 := combine (i := 17431) (n := 250) (k := 250) okZone076 okZone077
theorem join_75_78 : Proved 17181 750 := combine (i := 17181) (n := 250) (k := 500) okZone075 join_76_78
theorem join_72_78 : Proved 16423 1508 := combine (i := 16423) (n := 758) (k := 750) join_72_75 join_75_78
theorem join_79_81 : Proved 18181 501 := combine (i := 18181) (n := 250) (k := 251) okZone079 okZone080
theorem join_78_81 : Proved 17931 751 := combine (i := 17931) (n := 250) (k := 501) okZone078 join_79_81
theorem join_82_84 : Proved 18932 378 := combine (i := 18932) (n := 250) (k := 128) okZone082 okZone083
theorem join_81_84 : Proved 18682 628 := combine (i := 18682) (n := 250) (k := 378) okZone081 join_82_84
theorem join_78_84 : Proved 17931 1379 := combine (i := 17931) (n := 751) (k := 628) join_78_81 join_81_84
theorem join_72_84 : Proved 16423 2887 := combine (i := 16423) (n := 1508) (k := 1379) join_72_78 join_78_84
theorem join_85_87 : Proved 19435 500 := combine (i := 19435) (n := 250) (k := 250) okZone085 okZone086
theorem join_84_87 : Proved 19310 625 := combine (i := 19310) (n := 125) (k := 500) okZone084 join_85_87
theorem join_88_90 : Proved 20185 500 := combine (i := 20185) (n := 250) (k := 250) okZone088 okZone089
theorem join_87_90 : Proved 19935 750 := combine (i := 19935) (n := 250) (k := 500) okZone087 join_88_90
theorem join_84_90 : Proved 19310 1375 := combine (i := 19310) (n := 625) (k := 750) join_84_87 join_87_90
theorem join_91_93 : Proved 20811 250 := combine (i := 20811) (n := 125) (k := 125) okZone091 okZone092
theorem join_90_93 : Proved 20685 376 := combine (i := 20685) (n := 126) (k := 250) okZone090 join_91_93
theorem join_94_96 : Proved 21188 387 := combine (i := 21188) (n := 250) (k := 137) okZone094 okZone095
theorem join_93_96 : Proved 21061 514 := combine (i := 21061) (n := 127) (k := 387) okZone093 join_94_96
theorem join_90_96 : Proved 20685 890 := combine (i := 20685) (n := 376) (k := 514) join_90_93 join_93_96
theorem join_84_96 : Proved 19310 2265 := combine (i := 19310) (n := 1375) (k := 890) join_84_90 join_90_96
theorem join_72_96 : Proved 16423 5152 := combine (i := 16423) (n := 2887) (k := 2265) join_72_84 join_84_96
theorem join_48_96 : Proved 10541 11034 := combine (i := 10541) (n := 5882) (k := 5152) join_48_72 join_72_96
theorem join_0_96 : Proved 0 21575 := combine (i := 0) (n := 10541) (k := 11034) join_0_48 join_48_96
theorem allRows : Proved 0 21575 := join_0_96
end T22.Strong.Run
