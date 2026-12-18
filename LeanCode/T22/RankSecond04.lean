import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p148 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x80000000000000000000000000000000000000000000001f7834eab701f7e26891f943360af9cb007ffffffffffffffffffffffffffffffffffffffffffd2ed90ffdcd1448d2283bd758872d937e000080000000000000000000000000000000000000001163881371f2816ada39bc83a481a17f5c5c0000800000000000000000000000000000000000006249734e3c8f5ce7a270a30161d59290201b8000007ffffffffffffffffffffffffffffffffff7ff5953d8018d56e1a15c904d924b4b9dc9be880739d78000000000000000000000000000000032a91dca4bb1b3d9a6498b7aed5d1670f788edfd8374d0007fffffffffffffffffffffffffffff5b44c9cf2fb8fdf19bd39c747972a2ff85a03a0a2cc5c0000080000000000000000000000000011c344a9c3fca4edeacb69aa2932292287e0db9d1c1f1000000007fffffffffffffffffffffffff052002fb3e47334cc973a025a4d2de7829f30cc3c4a000000000008000000000000000000000008d57fa5e5b9e102619f8c501f5360aa3733d0bb02240000000000000⟩
private theorem poly148 : (p148).test ⟨0,1,1,4⟩ 292 = true := by decide +kernel
private def c148 : Splits := [(0,[593, 754, 834, 874, 894, 904])]
private theorem oj148 : Curve.complete j148 383 p148 :=
  standalone (s := c148) (by decide +kernel)
private theorem gj148 : test .joint ⟨0,1,1,4⟩ j148 :=
  from_curve oj148 poly148 (by decide +kernel)
private def cf148 : Patch := ⟨150,379,2,[(532,[1304, 1311, 1324, 1350, 1402])]⟩
private theorem of148 : Curve.complete f148 533 p148 :=
  transfer_sound (w := cf148) oj148 (by decide +kernel)
private theorem gf148 : test .full ⟨0,1,1,4⟩ f148 :=
  from_curve of148 poly148 (by decide +kernel)

theorem g148 : ∀ m, allowed m ⟨0,1,1,4⟩ → test m ⟨0,1,1,4⟩ (select m (Scalar.Kind.key ⟨0,1,1,4⟩))
  | .joint, _ => gj148
  | .full, _ => gf148
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p149 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x80000000000000000000000000000000000000000000001f7834eab701f7e26891f943360af9cb007ffffffffffffffffffffffffffffffffffffffffffd2ed90ffdcd1448d2283bd758872d937e000080000000000000000000000000000000000000000f241729da70027f59f0e337a481a17f5c5c0000800000000000000000000000000000000000009b3f8ec14e260c31e3baa669a1d59290201b8000007ffffffffffffffffffffffffffffffffff5a6bb771d8ab6ccde148d16071a4b4b9dc9be880739d7800000000000000000000000000000003fd58d3cd839900513ec1b7d95f81670f788edfd8374d0007fffffffffffffffffffffffffffff31bbc5510dfce85f857f77e3bbd442ff85a03a0a2cc5c000008000000000000000000000000001634bc884f5e9512c40a4e04f51935e287e0db9d1c1f1000000007ffffffffffffffffffffffffec5b7dc256928f8915c9786d8638a43f829f30cc3c4a00000000000800000000000000000000000b2ebf49faf7ef95cadae1afa18924003733d0bb02240000000000000⟩
private theorem poly149 : (p149).test ⟨0,1,1,5⟩ 292 = true := by decide +kernel
private def c149 : Splits := []
private theorem oj149 : Curve.complete j149 383 p149 :=
  standalone (s := c149) (by decide +kernel)
private theorem gj149 : test .joint ⟨0,1,1,5⟩ j149 :=
  from_curve oj149 poly149 (by decide +kernel)
private def cf149 : Patch := ⟨152,379,2,[(0,[658, 711, 738, 751, 758]),(535,[1311, 1324, 1350, 1402])]⟩
private theorem of149 : Curve.complete f149 536 p149 :=
  transfer_sound (w := cf149) oj149 (by decide +kernel)
private theorem gf149 : test .full ⟨0,1,1,5⟩ f149 :=
  from_curve of149 poly149 (by decide +kernel)

theorem g149 : ∀ m, allowed m ⟨0,1,1,5⟩ → test m ⟨0,1,1,5⟩ (select m (Scalar.Kind.key ⟨0,1,1,5⟩))
  | .joint, _ => gj149
  | .full, _ => gf149
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p160 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x8000000000000000000000000000000000000000000000054b7f2bed3dcc84ad74255d6e135ff8a07fffffffffffffffffffffffffffffffffffffffffff86aaca80cbdaef538363b5a2b86282a69e00800000000000000000000000000000000000000004633ae7ef74e188b61faba1536926ebe5f0c0007fffffffffffffffffffffffffffffffffffffeb32f9e0e480afd96b065cfe4108fd388f63e80000800000000000000000000000000000000000343cc2456154c27733f7d60facd2c0a79f404a8c1aeb7fffffffffffffffffffffffffffffffffc00f06a8a0c8f0118f073f11b9bc926be2fd0f95426c00800000000000000000000000000000001eacdb0dfb13ebf0dc37ae31f1148516af533e2a36b000008000000000000000000000000000000321faea8c4794570e7335512be4962c631e1905ebc000000080000000000000000000000000005d1c76ed28641a8881ed1247a7853b28dc31cfbfce00000000007ffffffffffffffffffffffffe223ced6612a3934152c0e282bd13749e99890d9f82000000000000⟩
private theorem poly160 : (p160).test ⟨0,1,2,0⟩ 292 = true := by decide +kernel
private def c160 : Splits := [(107,[193, 236, 257, 268])]
private theorem oj160 : Curve.complete j160 473 p160 :=
  standalone (s := c160) (by decide +kernel)
private theorem gj160 : test .joint ⟨0,1,2,0⟩ j160 :=
  from_curve oj160 poly160 (by decide +kernel)
private theorem of160 : Curve.complete f160 473 p160 :=
  oj160
private theorem gf160 : test .full ⟨0,1,2,0⟩ f160 :=
  from_curve of160 poly160 (by decide +kernel)

theorem g160 : ∀ m, allowed m ⟨0,1,2,0⟩ → test m ⟨0,1,2,0⟩ (select m (Scalar.Kind.key ⟨0,1,2,0⟩))
  | .joint, _ => gj160
  | .full, _ => gf160
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p161 : Curve.Power := ⟨153743125890096049540428428029248653854712528896000000,0x800000000000000000000000000000000000000000000001c3d50ea469eed6e47c0c747a067552e07fffffffffffffffffffffffffffffffffffffffffffd78e438043f3a51bd67691e0e820d6378a008000000000000000000000000000000000000000015e6eee3ed6db39175cdad29bcdb7a3f75040007ffffffffffffffffffffffffffffffffffffffb70946fc23bd740e6653479185854682fcbf800007ffffffffffffffffffffffffffffffffffff863023a0628a5bceb74a24249f0eae28a6ac38408f98000000000000000000000000000000000773451a8bb417c7fc11dbfccef098623f6545a871624007ffffffffffffffffffffffffffffffe4f2ec3c34130688f5b3bb408bf182c5ce51bbf6367900000800000000000000000000000000002f75b3d55c5629f588413f8f85354b20ecbb4b301f9400000007ffffffffffffffffffffffffffd7ab289662c344108f778a2dfd4d0a3b84965efea9a000000000080000000000000000000000000f19411dada403e06987935d7b8336034ddd859dfd6000000000000⟩
private theorem poly161 : (p161).test ⟨0,1,2,1⟩ 292 = true := by decide +kernel
private def c161 : Splits := []
private theorem oj161 : Curve.complete j161 226 p161 :=
  standalone (s := c161) (by decide +kernel)
private theorem gj161 : test .joint ⟨0,1,2,1⟩ j161 :=
  from_curve oj161 poly161 (by decide +kernel)
private def cf161 : Patch := ⟨88,188,38,[]⟩
private theorem of161 : Curve.complete f161 276 p161 :=
  transfer_sound (w := cf161) oj161 (by decide +kernel)
private theorem gf161 : test .full ⟨0,1,2,1⟩ f161 :=
  from_curve of161 poly161 (by decide +kernel)

theorem g161 : ∀ m, allowed m ⟨0,1,2,1⟩ → test m ⟨0,1,2,1⟩ (select m (Scalar.Kind.key ⟨0,1,2,1⟩))
  | .joint, _ => gj161
  | .full, _ => gf161
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p162 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x8000000000000000000000000000000000000000000000054b7f2bed3dcc84ad74255d6e135ff8a07fffffffffffffffffffffffffffffffffffffffffff86aaca80cbdaef538363b5a2b86282a69e00800000000000000000000000000000000000000003d35ead899441cdd60d754e536926ebe5f0c0007ffffffffffffffffffffffffffffffffffffff97080bda8e65babfb58ddd85108fd388f63e800007fffffffffffffffffffffffffffffffffff9e154b16c39f1ff650c3f77e0ed2c0a79f404a8c1aeb80000000000000000000000000000000030b2ae34bc2bffaecf7ab3fbbe07c926be2fd0f95426c007ffffffffffffffffffffffffffffff5bc6bbb858c0e876b472e8a02897c8516af533e2a36b00000800000000000000000000000000011c9017518140827bc0a04a080c817962c631e1905ebc00000007ffffffffffffffffffffffffff08312c177e0d56bad4ae6bef7555e9b28dc31cfbfce000000000080000000000000000000000007873b7dbb0adde0e64016608b9420cc9e99890d9f82000000000000⟩
private theorem poly162 : (p162).test ⟨0,1,2,2⟩ 292 = true := by decide +kernel
private def c162 : Splits := [(0,[568, 724, 802, 841, 861, 871, 876, 878]),(303,[1314, 1380, 1413, 1429, 1437, 1441, 1443, 1444])]
private theorem oj162 : Curve.complete j162 369 p162 :=
  standalone (s := c162) (by decide +kernel)
private theorem gj162 : test .joint ⟨0,1,2,2⟩ j162 :=
  from_curve oj162 poly162 (by decide +kernel)
private def cf162 : Patch := ⟨129,360,2,[]⟩
private theorem of162 : Curve.complete f162 491 p162 :=
  transfer_sound (w := cf162) oj162 (by decide +kernel)
private theorem gf162 : test .full ⟨0,1,2,2⟩ f162 :=
  from_curve of162 poly162 (by decide +kernel)

theorem g162 : ∀ m, allowed m ⟨0,1,2,2⟩ → test m ⟨0,1,2,2⟩ (select m (Scalar.Kind.key ⟨0,1,2,2⟩))
  | .joint, _ => gj162
  | .full, _ => gf162
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p163 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x8000000000000000000000000000000000000000000000054b7f2bed3dcc84ad74255d6e135ff8a07fffffffffffffffffffffffffffffffffffffffffff86aaca80cbdaef538363b5a2b86282a69e008000000000000000000000000000000000000000038b709056a3f1f066045a24d36926ebe5f0c00080000000000000000000000000000000000000008f442c0b19319543821e455908fd388f63e800007fffffffffffffffffffffffffffffffffff53018f7f74c44eb5df2a08353fd2c0a79f404a8c1aeb8000000000000000000000000000000004b0b8d19d53bb805aabfd4010f3dc926be2fd0f95426c007ffffffffffffffffffffffffffffff08b4b2bc1548bd5287ca9f7ead5b08516af533e2a36b0000080000000000000000000000000001aabf1322ed7e8716e87cd56189631162c631e1905ebc00000007fffffffffffffffffffffffffe8960de6bd3d0e143faf63954f2c4b4b28dc31cfbfce00000000008000000000000000000000000c39bac5e586fb07b8b6c11f8fffa7789e99890d9f82000000000000⟩
private theorem poly163 : (p163).test ⟨0,1,2,3⟩ 292 = true := by decide +kernel
private def c163 : Splits := [(0,[581, 738, 817, 856, 876, 886, 891, 893])]
private theorem oj163 : Curve.complete j163 446 p163 :=
  standalone (s := c163) (by decide +kernel)
private theorem gj163 : test .joint ⟨0,1,2,3⟩ j163 :=
  from_curve oj163 poly163 (by decide +kernel)
private def cf163 : Patch := ⟨142,437,2,[(0,[645, 700])]⟩
private theorem of163 : Curve.complete f163 581 p163 :=
  transfer_sound (w := cf163) oj163 (by decide +kernel)
private theorem gf163 : test .full ⟨0,1,2,3⟩ f163 :=
  from_curve of163 poly163 (by decide +kernel)

theorem g163 : ∀ m, allowed m ⟨0,1,2,3⟩ → test m ⟨0,1,2,3⟩ (select m (Scalar.Kind.key ⟨0,1,2,3⟩))
  | .joint, _ => gj163
  | .full, _ => gf163
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p164 : Curve.Power := ⟨153743125890096049540428428029248653854712528896000000,0x800000000000000000000000000000000000000000000001c3d50ea469eed6e47c0c747a067552e07fffffffffffffffffffffffffffffffffffffffffffd78e438043f3a51bd67691e0e820d6378a008000000000000000000000000000000000000000011680d10be68b5ba753bfa91bcdb7a3f750400080000000000000000000000000000000000000028f57de246ead2a2e8e74e6205854682fcbf800007fffffffffffffffffffffffffffffffffffad4f46a2b74dd47c79dab2f97af0eae28a6ac38408f980000000000000000000000000000000021cc23ffa4c3d01ed756fc02202698623f6545a871624007ffffffffffffffffffffffffffffff91e0e33ff09adb64c90b721f10b4c2c5ce51bbf636790000080000000000000000000000000000bda4afa6c8942e90b01dcae90216e320ecbb4b301f9400000007ffffffffffffffffffffffffff58dadaeab886ce99b5bf57937abbd53b84965efea9a000000000080000000000000000000000005a4135a05565d64d90f23f4dc23ba0c34ddd859dfd6000000000000⟩
private theorem poly164 : (p164).test ⟨0,1,2,4⟩ 292 = true := by decide +kernel
private def c164 : Splits := [(0,[586, 744, 823]),(401,[1308, 1315, 1328, 1354, 1406])]
private theorem oj164 : Curve.complete j164 402 p164 :=
  standalone (s := c164) (by decide +kernel)
private theorem gj164 : test .joint ⟨0,1,2,4⟩ j164 :=
  from_curve oj164 poly164 (by decide +kernel)
private def cf164 : Patch := ⟨148,398,2,[(0,[651, 703, 729, 742, 749, 752]),(548,[1304, 1306, 1309, 1315, 1328, 1353, 1404])]⟩
private theorem of164 : Curve.complete f164 549 p164 :=
  transfer_sound (w := cf164) oj164 (by decide +kernel)
private theorem gf164 : test .full ⟨0,1,2,4⟩ f164 :=
  from_curve of164 poly164 (by decide +kernel)

theorem g164 : ∀ m, allowed m ⟨0,1,2,4⟩ → test m ⟨0,1,2,4⟩ (select m (Scalar.Kind.key ⟨0,1,2,4⟩))
  | .joint, _ => gj164
  | .full, _ => gf164
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p165 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x8000000000000000000000000000000000000000000000054b7f2bed3dcc84ad74255d6e135ff8a07fffffffffffffffffffffffffffffffffffffffffff86aaca80cbdaef538363b5a2b86282a69e00800000000000000000000000000000000000000002fb9455f0c3523585f223d1d36926ebe5f0c000800000000000000000000000000000000000000ecccb08cf7edd67d3d49f1f6908fd388f63e800007ffffffffffffffffffffffffffffffffffebcda1850d70eac34fbf629a3a1d2c0a79f404a8c1aeb8000000000000000000000000000000007fbd4ae4075b28b3614a140bb1a9c926be2fd0f95426c007fffffffffffffffffffffffffffffe6290a0c38e58670a2e7a0d3bb6e188516af533e2a36b0000080000000000000000000000000002c71d0ac5c5fa904d3835ec1483264162c631e1905ebc00000007fffffffffffffffffffffffffd8bc043147f57f6564785d41feda24ab28dc31cfbfce0000000000800000000000000000000000159eb9563a7f35555da4169d98d6b4d09e99890d9f82000000000000⟩
private theorem poly165 : (p165).test ⟨0,1,2,5⟩ 292 = true := by decide +kernel
private def c165 : Splits := []
private theorem oj165 : Curve.complete j165 397 p165 :=
  standalone (s := c165) (by decide +kernel)
private theorem gj165 : test .joint ⟨0,1,2,5⟩ j165 :=
  from_curve oj165 poly165 (by decide +kernel)
private def cf165 : Patch := ⟨151,393,2,[(0,[654, 705, 730, 743, 749, 752]),(547,[1305, 1308, 1314, 1327, 1353, 1404])]⟩
private theorem of165 : Curve.complete f165 548 p165 :=
  transfer_sound (w := cf165) oj165 (by decide +kernel)
private theorem gf165 : test .full ⟨0,1,2,5⟩ f165 :=
  from_curve of165 poly165 (by decide +kernel)

theorem g165 : ∀ m, allowed m ⟨0,1,2,5⟩ → test m ⟨0,1,2,5⟩ (select m (Scalar.Kind.key ⟨0,1,2,5⟩))
  | .joint, _ => gj165
  | .full, _ => gf165
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
