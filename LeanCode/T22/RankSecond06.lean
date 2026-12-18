import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p194 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e0000800000000000000000000000000000000000000037a47b2a9a172aedf735dcb9dc6ecd4339c400007fffffffffffffffffffffffffffffffffffff4233dd23c7917a8d64e4ebeb4ca8df047ad20000007ffffffffffffffffffffffffffffffffffe7e575bac854230d5f2064737595f88c740f3cd2782cf8000000000000000000000000000000016177255669208969c67f6df06b4a4d74cf8e19294d240007fffffffffffffffffffffffffffffaf6393931fba2151bd58144dba13b0489c05ec0717bc00000080000000000000000000000000008f461701fd366be1a171f0ed36ea375f6fdf080a2f92000000007fffffffffffffffffffffffff83556f2168a0e27c2d5fdf76994914563be09cccb7d00000000000800000000000000000000000261eee8310ac44efa623f1370a81d6b8bf4591904870000000000000⟩
private theorem poly194 : (p194).test ⟨0,1,4,2⟩ 292 = true := by decide +kernel
private def c194 : Splits := [(51,[481, 568, 612, 634, 645, 650, 653]),(349,[957, 961, 970, 987, 1022, 1092, 1232])]
private theorem oj194 : Curve.complete j194 350 p194 :=
  standalone (s := c194) (by decide +kernel)
private theorem gj194 : test .joint ⟨0,1,4,2⟩ j194 :=
  from_curve oj194 poly194 (by decide +kernel)
private def cf194 : Patch := ⟨78,295,53,[]⟩
private theorem of194 : Curve.complete f194 376 p194 :=
  transfer_sound (w := cf194) oj194 (by decide +kernel)
private theorem gf194 : test .full ⟨0,1,4,2⟩ f194 :=
  from_curve of194 poly194 (by decide +kernel)

theorem g194 : ∀ m, allowed m ⟨0,1,4,2⟩ → test m ⟨0,1,4,2⟩ (select m (Scalar.Kind.key ⟨0,1,4,2⟩))
  | .joint, _ => gj194
  | .full, _ => gf194
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p195 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e0000800000000000000000000000000000000000000035650a410294ac0276ed036ddc6ecd4339c400007fffffffffffffffffffffffffffffffffffff7b29f896d92829d7a62eef538ca8df047ad20000007ffffffffffffffffffffffffffffffffffc25b97ef20e6ba6d26536ccf0e15f88c740f3cd2782cf800000000000000000000000000000002343e1c7f319e4c20a0a86e1af4fa4d74cf8e19294d240007fffffffffffffffffffffffffffff85da8f14fdfe0bbfa703efbcfc7550489c05ec0717bc0000008000000000000000000000000000d65d94eab3556e2f35603699f55b035f6fdf080a2f92000000007fffffffffffffffffffffffff43ed484b9382a7c0c083c629580079d63be09cccb7d000000000008000000000000000000000004bb2e8c4648d2e2639d9472f2dde0c18bf4591904870000000000000⟩
private theorem poly195 : (p195).test ⟨0,1,4,3⟩ 292 = true := by decide +kernel
private def c195 : Splits := [(10,[520, 642, 703, 733, 748, 756, 760, 762])]
private theorem oj195 : Curve.complete j195 364 p195 :=
  standalone (s := c195) (by decide +kernel)
private theorem gj195 : test .joint ⟨0,1,4,3⟩ j195 :=
  from_curve oj195 poly195 (by decide +kernel)
private def cf195 : Patch := ⟨113,350,12,[(0,[594, 623, 638, 645, 649])]⟩
private theorem of195 : Curve.complete f195 466 p195 :=
  transfer_sound (w := cf195) oj195 (by decide +kernel)
private theorem gf195 : test .full ⟨0,1,4,3⟩ f195 :=
  from_curve of195 poly195 (by decide +kernel)

theorem g195 : ∀ m, allowed m ⟨0,1,4,3⟩ → test m ⟨0,1,4,3⟩ (select m (Scalar.Kind.key ⟨0,1,4,3⟩))
  | .joint, _ => gj195
  | .full, _ => gf195
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p196 : Curve.Power := ⟨1229945007120768396323427424233989230837700231168000000,0x8000000000000000000000000000000000000000000000158a4de695b2c58fb2acdf3ad394f6ad807ffffffffffffffffffffffffffffffffffffffffffdf60f1112d9700cc852a1b9888077df2a00008000000000000000000000000000000000000000110c887279060f07a78c0e0b497a446bbdec00007fffffffffffffffffffffffffffffffffffffe6b55c034e3f9db5f7d2fb93eee2f5017e460000007ffffffffffffffffffffffffffffffffffdef09361287dc5eef9d77c638cdca82ed15a699b7d6458000000000000000000000000000000010257068d535eaf9d28f07a172a38c47c452f5db86f0c0007fffffffffffffffffffffffffffffc97083879ec0a764858fee6414f250183401f957b29400000080000000000000000000000000005f270646787c257eedc4d4179143efca7a9fad58ba86000000007fffffffffffffffffffffffffac2c607c94cc24571be28ef407929fc7694adeeee7f0000000000080000000000000000000000025c24bac92cf5d1eef2f89b7c5be15d2ea6c85dac2d0000000000000⟩
private theorem poly196 : (p196).test ⟨0,1,4,4⟩ 292 = true := by decide +kernel
private def c196 : Splits := [(0,[542, 677, 745, 779, 796, 804])]
private theorem oj196 : Curve.complete j196 379 p196 :=
  standalone (s := c196) (by decide +kernel)
private theorem gj196 : test .joint ⟨0,1,4,4⟩ j196 :=
  from_curve oj196 poly196 (by decide +kernel)
private def cf196 : Patch := ⟨131,375,2,[]⟩
private theorem of196 : Curve.complete f196 510 p196 :=
  transfer_sound (w := cf196) oj196 (by decide +kernel)
private theorem gf196 : test .full ⟨0,1,4,4⟩ f196 :=
  from_curve of196 poly196 (by decide +kernel)

theorem g196 : ∀ m, allowed m ⟨0,1,4,4⟩ → test m ⟨0,1,4,4⟩ (select m (Scalar.Kind.key ⟨0,1,4,4⟩))
  | .joint, _ => gj196
  | .full, _ => gf196
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p197 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e0000800000000000000000000000000000000000000030e6286dd38fae2b765b50d5dc6ecd4339c400007fffffffffffffffffffffffffffffffffffffed162f7cfc55886c28c2f6240ca8df047ad20000007ffffffffffffffffffffffffffffffffff7747dc57d20be92cb4b97d863f15f88c740f3cd2782cf800000000000000000000000000000003d9cc0ad0c299d18e54fa6e70085a4d74cf8e19294d240007fffffffffffffffffffffffffffff32c88618ba85e09b7a5ba69b813890489c05ec0717bc0000008000000000000000000000000001648c90bc1f9372ca5d3cc1f3723c9b5f6fdf080a2f92000000007ffffffffffffffffffffffffec51cfa9fe9463249e6cb938ed56f44d63be09cccb7d0000000000080000000000000000000000096dadd470c4f00936143f31f749676d8bf4591904870000000000000⟩
private theorem poly197 : (p197).test ⟨0,1,4,5⟩ 292 = true := by decide +kernel
private def c197 : Splits := [(387,[1229, 1233, 1242, 1260, 1296, 1368])]
private theorem oj197 : Curve.complete j197 388 p197 :=
  standalone (s := c197) (by decide +kernel)
private theorem gj197 : test .joint ⟨0,1,4,5⟩ j197 :=
  from_curve oj197 poly197 (by decide +kernel)
private def cf197 : Patch := ⟨140,384,2,[(528,[1230, 1232, 1236, 1245, 1262, 1297, 1367])]⟩
private theorem of197 : Curve.complete f197 529 p197 :=
  transfer_sound (w := cf197) oj197 (by decide +kernel)
private theorem gf197 : test .full ⟨0,1,4,5⟩ f197 :=
  from_curve of197 poly197 (by decide +kernel)

theorem g197 : ∀ m, allowed m ⟨0,1,4,5⟩ → test m ⟨0,1,4,5⟩ (select m (Scalar.Kind.key ⟨0,1,4,5⟩))
  | .joint, _ => gj197
  | .full, _ => gf197
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p208 : Curve.Power := ⟨1229945007120768396323427424233989230837700231168000000,0x8000000000000000000000000000000000000000000000158a4de695b2c58fb2acdf3ad394f6ad807ffffffffffffffffffffffffffffffffffffffffffdf60f1112d9700cc852a1b9888077df2a0000800000000000000000000000000000000000000013e3933e53cbe43aa5ef218d497a446bbdec00007fffffffffffffffffffffffffffffffffffff9df6c34a5d8348b0fa375a5d2ee2f5017e46000000800000000000000000000000000000000000f73d2f29e1d6797638690ebf7dca82ed15a699b7d6457ffffffffffffffffffffffffffffffffeea1b30953c7c8fc2a2e84945e98c47c452f5db86f0c000800000000000000000000000000000004b1211430550cc549cdcad1db430183401f957b294000000800000000000000000000000000001293d1705fa04569aae5c564f9317ca7a9fad58ba8600000000800000000000000000000000000057ffa80ef3fd3eb02c05e9a57077c7694adeeee7f000000000007fffffffffffffffffffffffee453ef521013e445b39b68b375c84b2ea6c85dac2d0000000000000⟩
private theorem poly208 : (p208).test ⟨0,1,5,0⟩ 292 = true := by decide +kernel
private def c208 : Splits := [(698,[699, 701, 704, 711, 725, 753, 809, 920])]
private theorem oj208 : Curve.complete j208 699 p208 :=
  standalone (s := c208) (by decide +kernel)
private theorem gj208 : test .joint ⟨0,1,5,0⟩ j208 :=
  from_curve oj208 poly208 (by decide +kernel)
private theorem of208 : Curve.complete f208 699 p208 :=
  oj208
private theorem gf208 : test .full ⟨0,1,5,0⟩ f208 :=
  from_curve of208 poly208 (by decide +kernel)

theorem g208 : ∀ m, allowed m ⟨0,1,5,0⟩ → test m ⟨0,1,5,0⟩ (select m (Scalar.Kind.key ⟨0,1,5,0⟩))
  | .joint, _ => gj208
  | .full, _ => gf208
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p209 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e00008000000000000000000000000000000000000000396b48d163e12dc471848b5bdc6ecd4339c400007fffffffffffffffffffffffffffffffffffff12da65522a20895d2ff0127fcca8df047ad20000008000000000000000000000000000000000008d19b0c32eace25f1c6bb1f8015f88c740f3cd2782cf8000000000000000000000000000000009eac1044c3d51dab58b48de7a57a4d74cf8e19294d240007fffffffffffffffffffffffffffffd75831b5a753dcd2e78271769b7e30489c05ec0717bc00000080000000000000000000000000004a93352dc80d0f5163f95aafad2a135f6fdf080a2f92000000007fffffffffffffffffffffffffc19fd82257bdbd00a3a7f86faf08ccd63be09cccb7d000000000007ffffffffffffffffffffffff063b720b6e4a403a5627999c971c378bf4591904870000000000000⟩
private theorem poly209 : (p209).test ⟨0,1,5,1⟩ 292 = true := by decide +kernel
private def c209 : Splits := []
private theorem oj209 : Curve.complete j209 446 p209 :=
  standalone (s := c209) (by decide +kernel)
private theorem gj209 : test .joint ⟨0,1,5,1⟩ j209 :=
  from_curve oj209 poly209 (by decide +kernel)
private def cf209 : Patch := ⟨1,212,234,[]⟩
private theorem of209 : Curve.complete f209 213 p209 :=
  transfer_sound (w := cf209) oj209 (by decide +kernel)
private theorem gf209 : test .full ⟨0,1,5,1⟩ f209 :=
  from_curve of209 poly209 (by decide +kernel)

theorem g209 : ∀ m, allowed m ⟨0,1,5,1⟩ → test m ⟨0,1,5,1⟩ (select m (Scalar.Kind.key ⟨0,1,5,1⟩))
  | .joint, _ => gj209
  | .full, _ => gf209
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p210 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e00008000000000000000000000000000000000000000372bd7e7cc5eaed8f13bb20fdc6ecd4339c400007fffffffffffffffffffffffffffffffffffff4bd080c53bb738a7713a15e80ca8df047ad20000007ffffffffffffffffffffffffffffffffffe347bd408b7d6585b8f9c37b1895f88c740f3cd2782cf8000000000000000000000000000000017173076d8c52e06232dd8e122f2a4d74cf8e19294d240007fffffffffffffffffffffffffffffadcf2d378597c740d12e4ce5dddfd0489c05ec0717bc000000800000000000000000000000000091aab3167e2c119ef7e7a05c6b9adf5f6fdf080a2f92000000007fffffffffffffffffffffffff8237b14c829f824536cbdf226dc032563be09cccb7d0000000000080000000000000000000000015f7b1620ac58d3a3917cf91eccdf8d8bf4591904870000000000000⟩
private theorem poly210 : (p210).test ⟨0,1,5,2⟩ 292 = true := by decide +kernel
private def c210 : Splits := [(567,[825, 828, 833, 844, 866, 909, 995, 1167])]
private theorem oj210 : Curve.complete j210 568 p210 :=
  standalone (s := c210) (by decide +kernel)
private theorem gj210 : test .joint ⟨0,1,5,2⟩ j210 :=
  from_curve oj210 poly210 (by decide +kernel)
private def cf210 : Patch := ⟨1,307,259,[]⟩
private theorem of210 : Curve.complete f210 312 p210 :=
  transfer_sound (w := cf210) oj210 (by decide +kernel)
private theorem gf210 : test .full ⟨0,1,5,2⟩ f210 :=
  from_curve of210 poly210 (by decide +kernel)

theorem g210 : ∀ m, allowed m ⟨0,1,5,2⟩ → test m ⟨0,1,5,2⟩ (select m (Scalar.Kind.key ⟨0,1,5,2⟩))
  | .joint, _ => gj210
  | .full, _ => gf210
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p211 : Curve.Power := ⟨1229945007120768396323427424233989230837700231168000000,0x8000000000000000000000000000000000000000000000158a4de695b2c58fb2acdf3ad394f6ad807ffffffffffffffffffffffffffffffffffffffffffdf60f1112d9700cc852a1b9888077df2a0000800000000000000000000000000000000000000011a42254bc49654f25a64841497a446bbdec00007fffffffffffffffffffffffffffffffffffffd6ecdebd6f19f7fb3b815dc56ee2f5017e460000007ffffffffffffffffffffffffffffffffffe9e9f526f6affef72ab99947905ca82ed15a699b7d645800000000000000000000000000000000c168aa321c458bb3045784bee848c47c452f5db86f0c0007fffffffffffffffffffffffffffffd6c20d9321493b3a3e48b81c6015d0183401f957b29400000080000000000000000000000000004840baffbc1906a42e9ca2030e03e3ca7a9fad58ba86000000007fffffffffffffffffffffffffc0efd8d239d5c283434fec9c6427dd47694adeeee7f0000000000080000000000000000000000013d9393674e2277aeeef0c835ab8ba12ea6c85dac2d0000000000000⟩
private theorem poly211 : (p211).test ⟨0,1,5,3⟩ 292 = true := by decide +kernel
private def c211 : Splits := [(45,[313, 316, 322, 333, 355, 399, 487, 575, 619, 641])]
private theorem oj211 : Curve.complete j211 381 p211 :=
  standalone (s := c211) (by decide +kernel)
private theorem gj211 : test .joint ⟨0,1,5,3⟩ j211 :=
  from_curve oj211 poly211 (by decide +kernel)
private def cf211 : Patch := ⟨84,332,47,[(0,[558, 569, 575, 578]),(419,[1002, 1006, 1014, 1030, 1062, 1125, 1252])]⟩
private theorem of211 : Curve.complete f211 420 p211 :=
  transfer_sound (w := cf211) oj211 (by decide +kernel)
private theorem gf211 : test .full ⟨0,1,5,3⟩ f211 :=
  from_curve of211 poly211 (by decide +kernel)

theorem g211 : ∀ m, allowed m ⟨0,1,5,3⟩ → test m ⟨0,1,5,3⟩ (select m (Scalar.Kind.key ⟨0,1,5,3⟩))
  | .joint, _ => gj211
  | .full, _ => gf211
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
