import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p176 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e000080000000000000000000000000000000000000003c9c004096d4a4d9fdc1b9fbdc6ecd4339c400007ffffffffffffffffffffffffffffffffffffec6ab029c303e5dded5fbbb1e0ca8df047ad2000000800000000000000000000000000000000003796e9cc5405b1d576e0f4b4a195f88c740f3cd2782cf7ffffffffffffffffffffffffffffffffabed54edb4f2ad03a5cf4d79940a4d74cf8e19294d24000800000000000000000000000000000040a02eafd54a686d62a24d7118450489c05ec0717bc0000007ffffffffffffffffffffffffffffeb27f1c1002c189231fb6248557f75f6fdf080a2f92000000008000000000000000000000000003437aa1f8deb829fdac126547632b563be09cccb7d000000000007fffffffffffffffffffffffeb1e37216ed12a37ebc566ebe17d49d8bf4591904870000000000000⟩
private theorem poly176 : (p176).test ⟨0,1,3,0⟩ 292 = true := by decide +kernel
private def c176 : Splits := [(0,[36, 54, 63, 68, 70, 71]),(78,[151, 152, 154, 158, 166, 182, 215])]
private theorem oj176 : Curve.complete j176 474 p176 :=
  standalone (s := c176) (by decide +kernel)
private theorem gj176 : test .joint ⟨0,1,3,0⟩ j176 :=
  from_curve oj176 poly176 (by decide +kernel)
private theorem of176 : Curve.complete f176 474 p176 :=
  oj176
private theorem gf176 : test .full ⟨0,1,3,0⟩ f176 :=
  from_curve of176 poly176 (by decide +kernel)

theorem g176 : ∀ m, allowed m ⟨0,1,3,0⟩ → test m ⟨0,1,3,0⟩ (select m (Scalar.Kind.key ⟨0,1,3,0⟩))
  | .joint, _ => gj176
  | .full, _ => gf176
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p177 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e000080000000000000000000000000000000000000003a5c8f56ff5225ee7d78e0afdc6ecd4339c400007ffffffffffffffffffffffffffffffffffffeffa11e0f41d50d291745be864ca8df047ad200000080000000000000000000000000000000000120d0c00ac9849353e13fd103a15f88c740f3cd2782cf8000000000000000000000000000000007eb44c167d706fba7ff84da41dba4d74cf8e19294d240007fffffffffffffffffffffffffffffda80fe6cdb9890f4bfd6004653e5f0489c05ec0717bc000000800000000000000000000000000045c9fd04c621c3d6b70dfbd143c8c35f6fdf080a2f92000000007fffffffffffffffffffffffffc3db53cc23c07d6e90cff918061a90d63be09cccb7d0000000000080000000000000000000000010b23162c2b2136e7f7abce404d97f38bf4591904870000000000000⟩
private theorem poly177 : (p177).test ⟨0,1,3,1⟩ 292 = true := by decide +kernel
private def c177 : Splits := []
private theorem oj177 : Curve.complete j177 259 p177 :=
  standalone (s := c177) (by decide +kernel)
private theorem gj177 : test .joint ⟨0,1,3,1⟩ j177 :=
  from_curve oj177 poly177 (by decide +kernel)
private def cf177 : Patch := ⟨61,194,65,[]⟩
private theorem of177 : Curve.complete f177 255 p177 :=
  transfer_sound (w := cf177) oj177 (by decide +kernel)
private theorem gf177 : test .full ⟨0,1,3,1⟩ f177 :=
  from_curve of177 poly177 (by decide +kernel)

theorem g177 : ∀ m, allowed m ⟨0,1,3,1⟩ → test m ⟨0,1,3,1⟩ (select m (Scalar.Kind.key ⟨0,1,3,1⟩))
  | .joint, _ => gj177
  | .full, _ => gf177
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p178 : Curve.Power := ⟨1229945007120768396323427424233989230837700231168000000,0x8000000000000000000000000000000000000000000000158a4de695b2c58fb2acdf3ad394f6ad807ffffffffffffffffffffffffffffffffffffffffffdf60f1112d9700cc852a1b9888077df2a0000800000000000000000000000000000000000000012b45f79cd4537aba9baad21497a446bbdec00007fffffffffffffffffffffffffffffffffffffbd87bdd61bce942672da95fa2ee2f5017e460000007fffffffffffffffffffffffffffffffffff9810f6701b8f58701c25723f0dca82ed15a699b7d645800000000000000000000000000000000707e6bbfc1fa10d073606f44e278c47c452f5db86f0c0007fffffffffffffffffffffffffffffe5a7fdfa3df42920e32b493c876d30183401f957b29400000080000000000000000000000000002ef5d3a47ec0420c18fec07f56132fca7a9fad58ba86000000007fffffffffffffffffffffffffd6d10efcc4e0c0e661514a98ec45fcc7694adeeee7f00000000000800000000000000000000000121763e15cdba98c5bbab0f40d673c32ea6c85dac2d0000000000000⟩
private theorem poly178 : (p178).test ⟨0,1,3,2⟩ 292 = true := by decide +kernel
private def c178 : Splits := [(2,[262, 266, 275, 292, 326, 395, 533, 670, 739, 773, 790, 799, 803, 805])]
private theorem oj178 : Curve.complete j178 351 p178 :=
  standalone (s := c178) (by decide +kernel)
private theorem gj178 : test .joint ⟨0,1,3,2⟩ j178 :=
  from_curve oj178 poly178 (by decide +kernel)
private def cf178 : Patch := ⟨123,340,4,[]⟩
private theorem of178 : Curve.complete f178 465 p178 :=
  transfer_sound (w := cf178) oj178 (by decide +kernel)
private theorem gf178 : test .full ⟨0,1,3,2⟩ f178 :=
  from_curve of178 poly178 (by decide +kernel)

theorem g178 : ∀ m, allowed m ⟨0,1,3,2⟩ → test m ⟨0,1,3,2⟩ (select m (Scalar.Kind.key ⟨0,1,3,2⟩))
  | .joint, _ => gj178
  | .full, _ => gf178
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p179 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e0000800000000000000000000000000000000000000035ddad83d04d28177ce72e17dc6ecd4339c400007fffffffffffffffffffffffffffffffffffff718d54f565026bbd99d9c556cca8df047ad20000007ffffffffffffffffffffffffffffffffffc6f950695dbd77f4cc7a0dc76b15f88c740f3cd2782cf80000000000000000000000000000000224423a680e6bf528344a4df9311a4d74cf8e19294d240007fffffffffffffffffffffffffffff876ef570982065d0932db724d8a930489c05ec0717bc0000008000000000000000000000000000d3f8f8d6325fc871deea872ac0aa5b5f6fdf080a2f92000000007fffffffffffffffffffffffff450b0620798407f7b717c67d83895bd63be09cccb7d000000000008000000000000000000000005bda25e56a73e5dba6e568d44b91e9f8bf4591904870000000000000⟩
private theorem poly179 : (p179).test ⟨0,1,3,3⟩ 292 = true := by decide +kernel
private def c179 : Splits := [(0,[560, 707, 781, 818, 836, 845, 850]),(372,[1353, 1417, 1449, 1465, 1473, 1477, 1479])]
private theorem oj179 : Curve.complete j179 403 p179 :=
  standalone (s := c179) (by decide +kernel)
private theorem gj179 : test .joint ⟨0,1,3,3⟩ j179 :=
  from_curve oj179 poly179 (by decide +kernel)
private def cf179 : Patch := ⟨141,394,2,[(0,[625, 670, 693, 704, 710])]⟩
private theorem of179 : Curve.complete f179 537 p179 :=
  transfer_sound (w := cf179) oj179 (by decide +kernel)
private theorem gf179 : test .full ⟨0,1,3,3⟩ f179 :=
  from_curve of179 poly179 (by decide +kernel)

theorem g179 : ∀ m, allowed m ⟨0,1,3,3⟩ → test m ⟨0,1,3,3⟩ (select m (Scalar.Kind.key ⟨0,1,3,3⟩))
  | .joint, _ => gj179
  | .full, _ => gf179
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p180 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e00008000000000000000000000000000000000000000339e3c9a38caa92bfc9e54cbdc6ecd4339c400007fffffffffffffffffffffffffffffffffffffaa83706876991b07db23c8bf0ca8df047ad20000007ffffffffffffffffffffffffffffffffffa16f729db6500f5493ad16230395f88c740f3cd2782cf800000000000000000000000000000002f7093190d6e9b7df0e734e23baca4d74cf8e19294d240007fffffffffffffffffffffffffffff5de5f0f27664503e7cd992941b0ad0489c05ec0717bc00000080000000000000000000000000011b1076bee87ecabf72d8ccd77f1b275f6fdf080a2f92000000007fffffffffffffffffffffffff05a2df4aa465cd3c4a3bad304240c1563be09cccb7d00000000000800000000000000000000000816e2026be54cf123a9abecc6eee1f58bf4591904870000000000000⟩
private theorem poly180 : (p180).test ⟨0,1,3,4⟩ 292 = true := by decide +kernel
private def c180 : Splits := [(394,[1274, 1282, 1297, 1328, 1389])]
private theorem oj180 : Curve.complete j180 395 p180 :=
  standalone (s := c180) (by decide +kernel)
private theorem gj180 : test .joint ⟨0,1,3,4⟩ j180 :=
  from_curve oj180 poly180 (by decide +kernel)
private def cf180 : Patch := ⟨149,391,2,[]⟩
private theorem of180 : Curve.complete f180 543 p180 :=
  transfer_sound (w := cf180) oj180 (by decide +kernel)
private theorem gf180 : test .full ⟨0,1,3,4⟩ f180 :=
  from_curve of180 poly180 (by decide +kernel)

theorem g180 : ∀ m, allowed m ⟨0,1,3,4⟩ → test m ⟨0,1,3,4⟩ (select m (Scalar.Kind.key ⟨0,1,3,4⟩))
  | .joint, _ => gj180
  | .full, _ => gf180
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p181 : Curve.Power := ⟨1229945007120768396323427424233989230837700231168000000,0x8000000000000000000000000000000000000000000000158a4de695b2c58fb2acdf3ad394f6ad807ffffffffffffffffffffffffffffffffffffffffffdf60f1112d9700cc852a1b9888077df2a000080000000000000000000000000000000000000001074ee9035c2b8c02971d3d5497a446bbdec00007ffffffffffffffffffffffffffffffffffffff67dd9492d654370b42499626ee2f5017e460000007ffffffffffffffffffffffffffffffffffd3f7319b5a4b8ce6c8f55f7f895ca82ed15a699b7d645800000000000000000000000000000001434562e88a77d3874d896f6f6c28c47c452f5db86f0c0007fffffffffffffffffffffffffffffbc1ef97c1c38138eccd724abc9ced0183401f957b2940000008000000000000000000000000000760d518d34df4459aced062c1483fbca7a9fad58ba86000000007fffffffffffffffffffffffff9768e826efc2862af475314baafd6247694adeeee7f0000000000080000000000000000000000037ab5e22b0bc92c2ef7006ec30c37192ea6c85dac2d0000000000000⟩
private theorem poly181 : (p181).test ⟨0,1,3,5⟩ 292 = true := by decide +kernel
private def c181 : Splits := []
private theorem oj181 : Curve.complete j181 397 p181 :=
  standalone (s := c181) (by decide +kernel)
private theorem gj181 : test .joint ⟨0,1,3,5⟩ j181 :=
  from_curve oj181 poly181 (by decide +kernel)
private def cf181 : Patch := ⟨152,393,2,[(548,[1295, 1309, 1337, 1393])]⟩
private theorem of181 : Curve.complete f181 549 p181 :=
  transfer_sound (w := cf181) oj181 (by decide +kernel)
private theorem gf181 : test .full ⟨0,1,3,5⟩ f181 :=
  from_curve of181 poly181 (by decide +kernel)

theorem g181 : ∀ m, allowed m ⟨0,1,3,5⟩ → test m ⟨0,1,3,5⟩ (select m (Scalar.Kind.key ⟨0,1,3,5⟩))
  | .joint, _ => gj181
  | .full, _ => gf181
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p192 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e000080000000000000000000000000000000000000003c235cfdc91c28c4f7c78f51dc6ecd4339c400007ffffffffffffffffffffffffffffffffffffed047a63da4641bf8e250e51acca8df047ad20000008000000000000000000000000000000000032f93152172ef44dd0ba53bc4495f88c740f3cd2782cf7ffffffffffffffffffffffffffffffffbbe93704d82503fc122d6d9b57ea4d74cf8e19294d2400080000000000000000000000000000002759c8f63324c75ea005d6f355070489c05ec0717bc000000800000000000000000000000000001171b3090f8674679956593ba089f5f6fdf080a2f9200000000800000000000000000000000000225bccd12dd57f3071812111bda49563be09cccb7d000000000007fffffffffffffffffffffffdaf6fa0068ea72827eb94546c3c96bf8bf4591904870000000000000⟩
private theorem poly192 : (p192).test ⟨0,1,4,0⟩ 292 = true := by decide +kernel
private def c192 : Splits := []
private theorem oj192 : Curve.complete j192 692 p192 :=
  standalone (s := c192) (by decide +kernel)
private theorem gj192 : test .joint ⟨0,1,4,0⟩ j192 :=
  from_curve oj192 poly192 (by decide +kernel)
private theorem of192 : Curve.complete f192 692 p192 :=
  oj192
private theorem gf192 : test .full ⟨0,1,4,0⟩ f192 :=
  from_curve of192 poly192 (by decide +kernel)

theorem g192 : ∀ m, allowed m ⟨0,1,4,0⟩ → test m ⟨0,1,4,0⟩ (select m (Scalar.Kind.key ⟨0,1,4,0⟩))
  | .joint, _ => gj192
  | .full, _ => gf192
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p193 : Curve.Power := ⟨1229945007120768396323427424233989230837700231168000000,0x8000000000000000000000000000000000000000000000158a4de695b2c58fb2acdf3ad394f6ad807ffffffffffffffffffffffffffffffffffffffffffdf60f1112d9700cc852a1b9888077df2a00008000000000000000000000000000000000000000134bf95c10888df327d4e757497a446bbdec00007fffffffffffffffffffffffffffffffffffffadbf40903ca8ee6bb688f82baee2f5017e4600000080000000000000000000000000000000000047a712ccfeb2e8f32a47407f45ca82ed15a699b7d6458000000000000000000000000000000002f900f648ae0ece64ec779eca088c47c452f5db86f0c0007ffffffffffffffffffffffffffffff2f98805c07cbcf69be412f4d290b0183401f957b2940000008000000000000000000000000000180f885dc25d233159d68e6ad2d323ca7a9fad58ba86000000007fffffffffffffffffffffffffeb94875269ea5f1288bea84148db3a47694adeeee7f00000000000800000000000000000000000002e516b3eee73e85b7a33bfa261e072ea6c85dac2d0000000000000⟩
private theorem poly193 : (p193).test ⟨0,1,4,1⟩ 292 = true := by decide +kernel
private def c193 : Splits := [(484,[714, 715, 718, 724, 736, 760, 807, 902, 1091])]
private theorem oj193 : Curve.complete j193 485 p193 :=
  standalone (s := c193) (by decide +kernel)
private theorem gj193 : test .joint ⟨0,1,4,1⟩ j193 :=
  from_curve oj193 poly193 (by decide +kernel)
private def cf193 : Patch := ⟨1,251,234,[]⟩
private theorem of193 : Curve.complete f193 252 p193 :=
  transfer_sound (w := cf193) oj193 (by decide +kernel)
private theorem gf193 : test .full ⟨0,1,4,1⟩ f193 :=
  from_curve of193 poly193 (by decide +kernel)

theorem g193 : ∀ m, allowed m ⟨0,1,4,1⟩ → test m ⟨0,1,4,1⟩ (select m (Scalar.Kind.key ⟨0,1,4,1⟩))
  | .joint, _ => gj193
  | .full, _ => gf193
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
