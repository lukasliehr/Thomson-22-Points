import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p212 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e0000800000000000000000000000000000000000000032acf6149d59b101f0a9ff77dc6ecd4339c400007fffffffffffffffffffffffffffffffffffffbdbcb7ab5ee4973bf3ce1cb88ca8df047ad20000007ffffffffffffffffffffffffffffffffff983401a93ca29445475fd4324995f88c740f3cd2782cf8000000000000000000000000000000031700f5bf1d4e65cfe72f8e67428a4d74cf8e19294d240007fffffffffffffffffffffffffffff5abd243b421f9c1ca48603c462a310489c05ec0717bc00000080000000000000000000000000011fd9aee7ea6a163a1fc42bb5e87c775f6fdf080a2f92000000007fffffffffffffffffffffffff036763a0d8630cce5d13ac87eb2efd563be09cccb7d00000000000800000000000000000000000611fa5e4b2875fa760827b8233866398bf4591904870000000000000⟩
private theorem poly212 : (p212).test ⟨0,1,5,4⟩ 292 = true := by decide +kernel
private def c212 : Splits := [(14,[286, 288, 292, 299, 313, 342, 399, 513])]
private theorem oj212 : Curve.complete j212 385 p212 :=
  standalone (s := c212) (by decide +kernel)
private theorem gj212 : test .joint ⟨0,1,5,4⟩ j212 :=
  from_curve oj212 poly212 (by decide +kernel)
private def cf212 : Patch := ⟨109,367,16,[(480,[1115, 1117, 1120, 1126, 1138, 1163, 1212, 1310])]⟩
private theorem of212 : Curve.complete f212 481 p212 :=
  transfer_sound (w := cf212) oj212 (by decide +kernel)
private theorem gf212 : test .full ⟨0,1,5,4⟩ f212 :=
  from_curve of212 poly212 (by decide +kernel)

theorem g212 : ∀ m, allowed m ⟨0,1,5,4⟩ → test m ⟨0,1,5,4⟩ (select m (Scalar.Kind.key ⟨0,1,5,4⟩))
  | .joint, _ => gj212
  | .full, _ => gf212
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p213 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e00008000000000000000000000000000000000000000306d852b05d732167061262bdc6ecd4339c400007ffffffffffffffffffffffffffffffffffffff6b2d31e707b468635182020cca8df047ad20000007ffffffffffffffffffffffffffffffffff72aa23dd95352ba50e92dc8de215f88c740f3cd2782cf800000000000000000000000000000003e9c7ece7e5cc2886c1588e91cc3a4d74cf8e19294d240007fffffffffffffffffffffffffffff31341fbd2063868a8e31df33a504b0489c05ec0717bc000000800000000000000000000000000166f12cd0a0891887b3b27162a6ed435f6fdf080a2f92000000007ffffffffffffffffffffffffec3ff3ccb0344d212f037933aa9e662d63be09cccb7d0000000000080000000000000000000000086b3a026066848ddf437d17a56e298f8bf4591904870000000000000⟩
private theorem poly213 : (p213).test ⟨0,1,5,5⟩ 292 = true := by decide +kernel
private def c213 : Splits := [(0,[530, 658, 722, 754, 770])]
private theorem oj213 : Curve.complete j213 386 p213 :=
  standalone (s := c213) (by decide +kernel)
private theorem gj213 : test .joint ⟨0,1,5,5⟩ j213 :=
  from_curve oj213 poly213 (by decide +kernel)
private def cf213 : Patch := ⟨124,382,2,[]⟩
private theorem of213 : Curve.complete f213 512 p213 :=
  transfer_sound (w := cf213) oj213 (by decide +kernel)
private theorem gf213 : test .full ⟨0,1,5,5⟩ f213 :=
  from_curve of213 poly213 (by decide +kernel)

theorem g213 : ∀ m, allowed m ⟨0,1,5,5⟩ → test m ⟨0,1,5,5⟩ (select m (Scalar.Kind.key ⟨0,1,5,5⟩))
  | .joint, _ => gj213
  | .full, _ => gf213
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p224 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e000080000000000000000000000000000000000000003b3216782dab309aebd339fddc6ecd4339c400007ffffffffffffffffffffffffffffffffffffee380ed808caf982cfafb39144ca8df047ad20000008000000000000000000000000000000000029bdc05d9d81793e846d11cb8a95f88c740f3cd2782cf7ffffffffffffffffffffffffffffffffdbe0fb331e89b1eceae9addedfaa4d74cf8e19294d240007fffffffffffffffffffffffffffffff4ccfd82eed985411acce9f7ce8b0489c05ec0717bc000000800000000000000000000000000005e0535992e3b2c12680c4722369ef5f6fdf080a2f92000000007fffffffffffffffffffffffffffea412346da978519f01168c4c885563be09cccb7d000000000007fffffffffffffffffffffffbaa87fbe5d1d0317a4a101fc8861b038bf4591904870000000000000⟩
private theorem poly224 : (p224).test ⟨0,1,6,0⟩ 292 = true := by decide +kernel
private def c224 : Splits := []
private theorem oj224 : Curve.complete j224 704 p224 :=
  standalone (s := c224) (by decide +kernel)
private theorem gj224 : test .joint ⟨0,1,6,0⟩ j224 :=
  from_curve oj224 poly224 (by decide +kernel)
private theorem of224 : Curve.complete f224 704 p224 :=
  oj224
private theorem gf224 : test .full ⟨0,1,6,0⟩ f224 :=
  from_curve of224 poly224 (by decide +kernel)

theorem g224 : ∀ m, allowed m ⟨0,1,6,0⟩ → test m ⟨0,1,6,0⟩ (select m (Scalar.Kind.key ⟨0,1,6,0⟩))
  | .joint, _ => gj224
  | .full, _ => gf224
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p225 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e0000800000000000000000000000000000000000000038f2a58e9628b1af6b8a60b1dc6ecd4339c400007fffffffffffffffffffffffffffffffffffff1c7708f39e4647773c453c7c8ca8df047ad2000000800000000000000000000000000000000000433e291f614109e4ba01a272315f88c740f3cd2782cf800000000000000000000000000000000aea7f25be70774a3c512ae09695a4d74cf8e19294d240007fffffffffffffffffffffffffffffd5c3cb5a0d3182c1fb58aa0ebf4a50489c05ec0717bc00000080000000000000000000000000004cf7d1424902b50eba6f0a1ee1dabb5f6fdf080a2f92000000007fffffffffffffffffffffffffc0821a4d71bc5cc9ad13f81b837fead63be09cccb7d000000000007fffffffffffffffffffffffe03c79ffb0fdec4e385657f4abbde598bf4591904870000000000000⟩
private theorem poly225 : (p225).test ⟨0,1,6,1⟩ 292 = true := by decide +kernel
private def c225 : Splits := []
private theorem oj225 : Curve.complete j225 428 p225 :=
  standalone (s := c225) (by decide +kernel)
private theorem gj225 : test .joint ⟨0,1,6,1⟩ j225 :=
  from_curve oj225 poly225 (by decide +kernel)
private def cf225 : Patch := ⟨1,194,234,[]⟩
private theorem of225 : Curve.complete f225 195 p225 :=
  transfer_sound (w := cf225) oj225 (by decide +kernel)
private theorem gf225 : test .full ⟨0,1,6,1⟩ f225 :=
  from_curve of225 poly225 (by decide +kernel)

theorem g225 : ∀ m, allowed m ⟨0,1,6,1⟩ → test m ⟨0,1,6,1⟩ (select m (Scalar.Kind.key ⟨0,1,6,1⟩))
  | .joint, _ => gj225
  | .full, _ => gf225
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p226 : Curve.Power := ⟨1229945007120768396323427424233989230837700231168000000,0x8000000000000000000000000000000000000000000000158a4de695b2c58fb2acdf3ad394f6ad807ffffffffffffffffffffffffffffffffffffffffffdf60f1112d9700cc852a1b9888077df2a00008000000000000000000000000000000000000000123bbc36ff8cbb96a3c08277497a446bbdec00007fffffffffffffffffffffffffffffffffffffc72461778ff452407f2fbff6eee2f5017e460000007fffffffffffffffffffffffffffffffffff4e356ecc4e237ff5b9bb62b93dca82ed15a699b7d645800000000000000000000000000000000807a4dd6e52c67c8dfbe8f66a658c47c452f5db86f0c0007fffffffffffffffffffffffffffffe413979ea3d1cf0ff70181d4ab3950183401f957b2940000008000000000000000000000000000315a6fb8ffb5e7c96f746fee8ac3d7ca7a9fad58ba86000000007fffffffffffffffffffffffffd5b35127dedf60af6abd4a44c0bd1ac7694adeeee7f0000000000080000000000000000000000001f026c056f4f1d6eeae8f4eefb35e52ea6c85dac2d0000000000000⟩
private theorem poly226 : (p226).test ⟨0,1,6,2⟩ 292 = true := by decide +kernel
private def c226 : Splits := [(497,[758, 764, 776, 800, 847, 942, 1132])]
private theorem oj226 : Curve.complete j226 498 p226 :=
  standalone (s := c226) (by decide +kernel)
private theorem gj226 : test .joint ⟨0,1,6,2⟩ j226 :=
  from_curve oj226 poly226 (by decide +kernel)
private def cf226 : Patch := ⟨1,237,259,[]⟩
private theorem of226 : Curve.complete f226 242 p226 :=
  transfer_sound (w := cf226) oj226 (by decide +kernel)
private theorem gf226 : test .full ⟨0,1,6,2⟩ f226 :=
  from_curve of226 poly226 (by decide +kernel)

theorem g226 : ∀ m, allowed m ⟨0,1,6,2⟩ → test m ⟨0,1,6,2⟩ (select m (Scalar.Kind.key ⟨0,1,6,2⟩))
  | .joint, _ => gj226
  | .full, _ => gf226
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p227 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e000080000000000000000000000000000000000000003473c3bb6723b3d86af8ae19dc6ecd4339c400007fffffffffffffffffffffffffffffffffffff8e633fd9c173a60bbed9434d0ca8df047ad20000007ffffffffffffffffffffffffffffffffffb92026faa7393f5dda062ade5415f88c740f3cd2782cf8000000000000000000000000000000025435e0ad7802fa117964ae5e7cba4d74cf8e19294d240007fffffffffffffffffffffffffffff82b1c25dc9b9579dceb060ed440d90489c05ec0717bc0000008000000000000000000000000000db26cd13b540b9a9e24b95785ebc535f6fdf080a2f92000000007fffffffffffffffffffffffff41b1cca1c77fe752d35bc58100eeb5d63be09cccb7d000000000008000000000000000000000002b646e8258bfbebb5fc103e4f2765058bf4591904870000000000000⟩
private theorem poly227 : (p227).test ⟨0,1,6,3⟩ 292 = true := by decide +kernel
private def c227 : Splits := []
private theorem oj227 : Curve.complete j227 452 p227 :=
  standalone (s := c227) (by decide +kernel)
private theorem gj227 : test .joint ⟨0,1,6,3⟩ j227 :=
  from_curve oj227 poly227 (by decide +kernel)
private def cf227 : Patch := ⟨12,343,107,[(358,[895, 897, 902, 912, 931, 969, 1046, 1199])]⟩
private theorem of227 : Curve.complete f227 359 p227 :=
  transfer_sound (w := cf227) oj227 (by decide +kernel)
private theorem gf227 : test .full ⟨0,1,6,3⟩ f227 :=
  from_curve of227 poly227 (by decide +kernel)

theorem g227 : ∀ m, allowed m ⟨0,1,6,3⟩ → test m ⟨0,1,6,3⟩ (select m (Scalar.Kind.key ⟨0,1,6,3⟩))
  | .joint, _ => gj227
  | .full, _ => gf227
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p228 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x8000000000000000000000000000000000000000000000409ee9b3c11850af18069db07abee408807ffffffffffffffffffffffffffffffffffffffffff9e22d33388c502658f7e52c9981679d7e00008000000000000000000000000000000000000000323452d1cfa134eceaafd4cddc6ecd4339c400007fffffffffffffffffffffffffffffffffffffc7595b4cd30a5556002346b54ca8df047ad20000007ffffffffffffffffffffffffffffffffff9396492effcbd6bda1393339ec95f88c740f3cd2782cf80000000000000000000000000000000326fcd7d64080bcc8538dae89066a4d74cf8e19294d240007fffffffffffffffffffffffffffff5928bddfa7fd420bb85c3c5c866f30489c05ec0717bc0000008000000000000000000000000001223e4afc6b5fbbf77639db251d2d1f5f6fdf080a2f92000000007fffffffffffffffffffffffff0249a5cbf261ac97667fac33bfa61b563be09cccb7d0000000000080000000000000000000000050f868c3aca0a7f1f37659dd15d285b8bf4591904870000000000000⟩
private theorem poly228 : (p228).test ⟨0,1,6,4⟩ 292 = true := by decide +kernel
private def c228 : Splits := [(43,[490, 578, 622, 644, 655, 661]),(397,[1023, 1027, 1035, 1050, 1081, 1142, 1265])]
private theorem oj228 : Curve.complete j228 398 p228 :=
  standalone (s := c228) (by decide +kernel)
private theorem gj228 : test .joint ⟨0,1,6,4⟩ j228 :=
  from_curve oj228 poly228 (by decide +kernel)
private def cf228 : Patch := ⟨88,351,45,[(0,[563, 572, 576]),(444,[1025, 1027, 1031, 1039, 1054, 1084, 1144, 1265])]⟩
private theorem of228 : Curve.complete f228 445 p228 :=
  transfer_sound (w := cf228) oj228 (by decide +kernel)
private theorem gf228 : test .full ⟨0,1,6,4⟩ f228 :=
  from_curve of228 poly228 (by decide +kernel)

theorem g228 : ∀ m, allowed m ⟨0,1,6,4⟩ → test m ⟨0,1,6,4⟩ (select m (Scalar.Kind.key ⟨0,1,6,4⟩))
  | .joint, _ => gj228
  | .full, _ => gf228
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p229 : Curve.Power := ⟨1229945007120768396323427424233989230837700231168000000,0x8000000000000000000000000000000000000000000000158a4de695b2c58fb2acdf3ad394f6ad807ffffffffffffffffffffffffffffffffffffffffffdf60f1112d9700cc852a1b9888077df2a000080000000000000000000000000000000000000000ffc4b4d680a3cab2377a92b497a446bbdec000080000000000000000000000000000000000000001a7ceaa18b018ac079c35f2ee2f5017e460000007ffffffffffffffffffffffffffffffffffcf5979211d74cf5f22cebe872c5ca82ed15a699b7d645800000000000000000000000000000001534144ffadaa2a7fb9e78f913008c47c452f5db86f0c0007fffffffffffffffffffffffffffffba8a93208215b97de0ad5d43ed9af0183401f957b29400000080000000000000000000000000007871eda1b5d4ea170362b59b4934a3ca7a9fad58ba86000000007fffffffffffffffffffffffff964b2a5209c125f3fde130f77f748047694adeeee7f0000000000080000000000000000000000027842101aad5db0d8263e547130f93b2ea6c85dac2d0000000000000⟩
private theorem poly229 : (p229).test ⟨0,1,6,5⟩ 292 = true := by decide +kernel
private def c229 : Splits := [(18,[511, 620, 675, 702, 716, 723, 726]),(397,[1114, 1120, 1133, 1158, 1208, 1309])]
private theorem oj229 : Curve.complete j229 398 p229 :=
  standalone (s := c229) (by decide +kernel)
private theorem gj229 : test .joint ⟨0,1,6,5⟩ j229 :=
  from_curve oj229 poly229 (by decide +kernel)
private def cf229 : Patch := ⟨107,376,20,[]⟩
private theorem of229 : Curve.complete f229 490 p229 :=
  transfer_sound (w := cf229) oj229 (by decide +kernel)
private theorem gf229 : test .full ⟨0,1,6,5⟩ f229 :=
  from_curve of229 poly229 (by decide +kernel)

theorem g229 : ∀ m, allowed m ⟨0,1,6,5⟩ → test m ⟨0,1,6,5⟩ (select m (Scalar.Kind.key ⟨0,1,6,5⟩))
  | .joint, _ => gj229
  | .full, _ => gf229
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
