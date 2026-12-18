import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p737 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002d1e09c7e0c7f0a340fd51d30a2dfc838b9600007fffffffffffffffffffffffffffffffffffff3bf526a8604dc0e5c6d15b19dbbe15bc6ac4400000800000000000000000000000000000000000e3926292d6ff7726c35862e6110e0c9dc4b0181c95858000000000000000000000000000000004d89c13d03067cc207d1f396fe86e50fd84d45177e3b4007fffffffffffffffffffffffffffffea9e2ba77c488ec76c7878bee2ba23d64e1411fb6bd840000080000000000000000000000000002853c0a53339506a8102e18300098aa170dde8dd0b65800000007fffffffffffffffffffffffffdf61cc8a11f2e23611e8d3413d8d7c60e4a48f1d447400000000007fffffffffffffffffffffffd9efe8f5f23557476d2eacfc5be06f95c3ff71874010000000000000⟩
private theorem poly737 : (p737).test ⟨0,5,6,1⟩ 292 = true := by decide +kernel
private def c737 : Splits := []
private theorem oj737 : Curve.complete j737 401 p737 :=
  standalone (s := c737) (by decide +kernel)
private theorem gj737 : test .joint ⟨0,5,6,1⟩ j737 :=
  from_curve oj737 poly737 (by decide +kernel)
private def cf737 : Patch := ⟨1,167,234,[]⟩
private theorem of737 : Curve.complete f737 168 p737 :=
  transfer_sound (w := cf737) oj737 (by decide +kernel)
private theorem gf737 : test .full ⟨0,5,6,1⟩ f737 :=
  from_curve of737 poly737 (by decide +kernel)

theorem g737 : ∀ m, allowed m ⟨0,5,6,1⟩ → test m ⟨0,5,6,1⟩ (select m (Scalar.Kind.key ⟨0,5,6,1⟩))
  | .joint, _ => gj737
  | .full, _ => gf737
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p738 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000eaa1b1bb1ace5b9d59da1b9ae0f542bd93200007fffffffffffffffffffffffffffffffffffffc82566cb4db3082e4d277444a93f5c942396c000007fffffffffffffffffffffffffffffffffffe7c126bc8931660c54503740f1af5989ec3ab2b431d78000000000000000000000000000000003cf9bef077c1ca09d1a2268ec11fa1aff2c46c5d2a13c007ffffffffffffffffffffffffffffff1f3387823ce2bff75c4ccd22bf8fbf21a06b0a923f2c000008000000000000000000000000000194a7fddda1845db18fe01731fc0a58b259f4d9f03cc800000007fffffffffffffffffffffffffea8f3db50d21419d73d39788def8650af6e18509c17c00000000007ffffffffffffffffffffffff9934cb2340c994b925872a82484d8c1ebffd0826ab0000000000000⟩
private theorem poly738 : (p738).test ⟨0,5,6,2⟩ 292 = true := by decide +kernel
private def c738 : Splits := []
private theorem oj738 : Curve.complete j738 411 p738 :=
  standalone (s := c738) (by decide +kernel)
private theorem gj738 : test .joint ⟨0,5,6,2⟩ j738 :=
  from_curve oj738 poly738 (by decide +kernel)
private def cf738 : Patch := ⟨1,150,259,[(153,[670, 673, 680, 693, 719, 771, 876, 1086])]⟩
private theorem of738 : Curve.complete f738 154 p738 :=
  transfer_sound (w := cf738) oj738 (by decide +kernel)
private theorem gf738 : test .full ⟨0,5,6,2⟩ f738 :=
  from_curve of738 poly738 (by decide +kernel)

theorem g738 : ∀ m, allowed m ⟨0,5,6,2⟩ → test m ⟨0,5,6,2⟩ (select m (Scalar.Kind.key ⟨0,5,6,2⟩))
  | .joint, _ => gj738
  | .full, _ => gf738
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p739 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002ade98de494571b7c0b478870a2dfc838b9600007fffffffffffffffffffffffffffffffffffff74eb421b71e47030081b5e821bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffe8af485d86028ed233688e89f990e0c9dc4b0181c95858000000000000000000000000000000012050b865cb843f78e1faf3c18836e50fd84d45177e3b4007fffffffffffffffffffffffffffffc11527295a8c79355624542e251bc3d64e1411fb6bd840000080000000000000000000000000006f6b3e8de95852b814f1272fbe7a56a170dde8dd0b65800000007fffffffffffffffffffffffff9ff9a5b43cd4a77aa50cb9f3fc44e1e0e4a48f1d447400000000007fffffffffffffffffffffffff83e3374616407e00e402f47f3ca4f5c3ff71874010000000000000⟩
private theorem poly739 : (p739).test ⟨0,5,6,3⟩ 292 = true := by decide +kernel
private def c739 : Splits := []
private theorem oj739 : Curve.complete j739 466 p739 :=
  standalone (s := c739) (by decide +kernel)
private theorem gj739 : test .joint ⟨0,5,6,3⟩ j739 :=
  from_curve oj739 poly739 (by decide +kernel)
private def cf739 : Patch := ⟨1,194,270,[]⟩
private theorem of739 : Curve.complete f739 199 p739 :=
  transfer_sound (w := cf739) oj739 (by decide +kernel)
private theorem gf739 : test .full ⟨0,5,6,3⟩ f739 :=
  from_curve of739 poly739 (by decide +kernel)

theorem g739 : ∀ m, allowed m ⟨0,5,6,3⟩ → test m ⟨0,5,6,3⟩ (select m (Scalar.Kind.key ⟨0,5,6,3⟩))
  | .joint, _ => gj739
  | .full, _ => gf739
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p740 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000029bee0697d84324200900be10a2dfc838b9600007fffffffffffffffffffffffffffffffffffff91664fd4faafc7d528c060363bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffd5ea5977b24bda82170212b7c5d0e0c9dc4b0181c958580000000000000000000000000000000189b433fa2fc320d44f0f73d6cd0ee50fd84d45177e3b4007fffffffffffffffffffffffffffffac50a4ea49ae6e6c4afa41e5c64c93d64e1411fb6bd8400000800000000000000000000000000092f6fd824467d3dedee84a061db2bca170dde8dd0b65800000007fffffffffffffffffffffffff8045924952458a1cee9ead4d5ba094a0e4a48f1d44740000000000800000000000000000000000124de057f006b5194abeadf090eabfa5c3ff71874010000000000000⟩
private theorem poly740 : (p740).test ⟨0,5,6,4⟩ 292 = true := by decide +kernel
private def c740 : Splits := [(537,[810, 813, 818, 829, 851, 895, 983, 1159])]
private theorem oj740 : Curve.complete j740 538 p740 :=
  standalone (s := c740) (by decide +kernel)
private theorem gj740 : test .joint ⟨0,5,6,4⟩ j740 :=
  from_curve oj740 poly740 (by decide +kernel)
private def cf740 : Patch := ⟨1,260,276,[(265,[854, 897, 984, 1158])]⟩
private theorem of740 : Curve.complete f740 266 p740 :=
  transfer_sound (w := cf740) oj740 (by decide +kernel)
private theorem gf740 : test .full ⟨0,5,6,4⟩ f740 :=
  from_curve of740 poly740 (by decide +kernel)

theorem g740 : ∀ m, allowed m ⟨0,5,6,4⟩ → test m ⟨0,5,6,4⟩ (select m (Scalar.Kind.key ⟨0,5,6,4⟩))
  | .joint, _ => gj740
  | .full, _ => gf740
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p741 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000d8a62a6e5eba64415793513ae0f542bd93200007fffffffffffffffffffffffffffffffffffffe4a07484d67e5fd36dcc75f8c93f5c942396c000007ffffffffffffffffffffffffffffffffffebb72385f4dc6210a8de87a1db5af5989ec3ab2b431d7800000000000000000000000000000000a65d3a84dc00ab653eb6a6a405f7a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffdd2eb63912f021366a9aba89cd29cbf21a06b0a923f2c0000080000000000000000000000000003cd63ed23527c701e2f524497ef90b8b259f4d9f03cc800000007fffffffffffffffffffffffffcadb2a4a2292243fbd658ae23e5417caf6e18509c17c00000000008000000000000000000000000c5d49d2ddfd0de6dc331da43632f371ebffd0826ab0000000000000⟩
private theorem poly741 : (p741).test ⟨0,5,6,5⟩ 292 = true := by decide +kernel
private def c741 : Splits := [(105,[381, 383, 388, 397, 416, 454])]
private theorem oj741 : Curve.complete j741 472 p741 :=
  standalone (s := c741) (by decide +kernel)
private theorem gj741 : test .joint ⟨0,5,6,5⟩ j741 :=
  from_curve oj741 poly741 (by decide +kernel)
private def cf741 : Patch := ⟨1,341,129,[(346,[902, 907, 917, 936, 974, 1050, 1202])]⟩
private theorem of741 : Curve.complete f741 347 p741 :=
  transfer_sound (w := cf741) oj741 (by decide +kernel)
private theorem gf741 : test .full ⟨0,5,6,5⟩ f741 :=
  from_curve of741 poly741 (by decide +kernel)

theorem g741 : ∀ m, allowed m ⟨0,5,6,5⟩ → test m ⟨0,5,6,5⟩ (select m (Scalar.Kind.key ⟨0,5,6,5⟩))
  | .joint, _ => gj741
  | .full, _ => gf741
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p742 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf00008000000000000000000000000000000000000000277f6f7fe601b356804732950a2dfc838b9600007fffffffffffffffffffffffffffffffffffffca5c6b480c46771f6a0a639e7bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffb0607bac0ade71e1de351b135e50e0c9dc4b0181c95858000000000000000000000000000000025c7b2b22f840e38b2938740156bee50fd84d45177e3b4007fffffffffffffffffffffffffffff82c7a06c27f258da34a61d5508ae33d64e1411fb6bd84000008000000000000000000000000000da0e7b6afa86d62c72d68fb2dc2388a170dde8dd0b65800000007fffffffffffffffffffffffff40dd6b737d274f6181c294001a57fa20e4a48f1d4474000000000080000000000000000000000037e1da9943e79e4fde7403e8b446f505c3ff71874010000000000000⟩
private theorem poly742 : (p742).test ⟨0,5,6,6⟩ 292 = true := by decide +kernel
private def c742 : Splits := [(55,[334, 336, 340, 349, 367, 403, 475, 547, 583, 601, 610])]
private theorem oj742 : Curve.complete j742 421 p742 :=
  standalone (s := c742) (by decide +kernel)
private theorem gj742 : test .joint ⟨0,5,6,6⟩ j742 :=
  from_curve oj742 poly742 (by decide +kernel)
private def cf742 : Patch := ⟨63,362,57,[(431,[1004, 1020, 1052, 1117, 1247])]⟩
private theorem of742 : Curve.complete f742 432 p742 :=
  transfer_sound (w := cf742) oj742 (by decide +kernel)
private theorem gf742 : test .full ⟨0,5,6,6⟩ f742 :=
  from_curve of742 poly742 (by decide +kernel)

theorem g742 : ∀ m, allowed m ⟨0,5,6,6⟩ → test m ⟨0,5,6,6⟩ (select m (Scalar.Kind.key ⟨0,5,6,6⟩))
  | .joint, _ => gj742
  | .full, _ => gf742
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p743 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf00008000000000000000000000000000000000000000265fb70b1a4073e0c022c5ef0a2dfc838b9600007fffffffffffffffffffffffffffffffffffffe6d779019511cec48aaf65529bbe15bc6ac44000007ffffffffffffffffffffffffffffffffff9d9b8cc63727bd91c1ce9f412a90e0c9dc4b0181c9585800000000000000000000000000000002c5dea6b75c7fc4e6964cf4169b96e50fd84d45177e3b4007fffffffffffffffffffffffffffff6e031e2d17144e11297c0b0ca9df03d64e1411fb6bd84000008000000000000000000000000000fd9a3a5f559657533ccdb2893b5beea170dde8dd0b65800000007fffffffffffffffffffffffff2129580892983203cb54875979b3ace0e4a48f1d447400000000008000000000000000000000004aabd7b9edd812eb284eaee4c5f50fb5c3ff71874010000000000000⟩
private theorem poly743 : (p743).test ⟨0,5,6,7⟩ 292 = true := by decide +kernel
private def c743 : Splits := [(33,[492, 582, 627, 650, 661]),(419,[1059, 1061, 1065, 1072, 1086, 1114, 1171, 1284])]
private theorem oj743 : Curve.complete j743 420 p743 :=
  standalone (s := c743) (by decide +kernel)
private theorem gj743 : test .joint ⟨0,5,6,7⟩ j743 :=
  from_curve oj743 poly743 (by decide +kernel)
private def cf743 : Patch := ⟨97,383,35,[(487,[1065, 1067, 1070, 1077, 1091, 1119, 1174, 1285])]⟩
private theorem of743 : Curve.complete f743 488 p743 :=
  transfer_sound (w := cf743) oj743 (by decide +kernel)
private theorem gf743 : test .full ⟨0,5,6,7⟩ f743 :=
  from_curve of743 poly743 (by decide +kernel)

theorem g743 : ∀ m, allowed m ⟨0,5,6,7⟩ → test m ⟨0,5,6,7⟩ (select m (Scalar.Kind.key ⟨0,5,6,7⟩))
  | .joint, _ => gj743
  | .full, _ => gf743
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p744 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000c6aaa321a2a66ce5554c86dae0f542bd932000080000000000000000000000000000000000000011b823e5f49b7788e7177ace93f5c942396c000007ffffffffffffffffffffffffffffffffffd8f234a02125adc08c780bcfa79af5989ec3ab2b431d78000000000000000000000000000000010fc0b619403f8cc0abcb26b94acfa1aff2c46c5d2a13c007fffffffffffffffffffffffffffffc86a33fa0212166d5f70a8416e5a9bf21a06b0a923f2c0000080000000000000000000000000006061fdc690374828acec471fde31718b259f4d9f03cc800000007fffffffffffffffffffffffffab2716df380306e206f77e3b9dafca8af6e18509c17c00000000008000000000000000000000001f2746f387ed8282260dc8a047e10e21ebffd0826ab0000000000000⟩
private theorem poly744 : (p744).test ⟨0,5,6,8⟩ 292 = true := by decide +kernel
private def c744 : Splits := [(17,[309, 322, 348, 400, 504]),(418,[1136, 1161, 1211, 1311])]
private theorem oj744 : Curve.complete j744 419 p744 :=
  standalone (s := c744) (by decide +kernel)
private theorem gj744 : test .joint ⟨0,5,6,8⟩ j744 :=
  from_curve oj744 poly744 (by decide +kernel)
private def cf744 : Patch := ⟨107,398,19,[(0,[584, 595, 600, 603]),(512,[1129, 1141, 1165, 1214, 1311])]⟩
private theorem of744 : Curve.complete f744 513 p744 :=
  transfer_sound (w := cf744) oj744 (by decide +kernel)
private theorem gf744 : test .full ⟨0,5,6,8⟩ f744 :=
  from_curve of744 poly744 (by decide +kernel)

theorem g744 : ∀ m, allowed m ⟨0,5,6,8⟩ → test m ⟨0,5,6,8⟩ (select m (Scalar.Kind.key ⟨0,5,6,8⟩))
  | .joint, _ => gj744
  | .full, _ => gf744
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p745 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002420462182bdf4f53fd9eca30a2dfc838b960000800000000000000000000000000000000000001fcd9474a6a87e0ecbf968badbbe15bc6ac44000007ffffffffffffffffffffffffffffffffff7811aefa8fba54f18901a79cc310e0c9dc4b0181c958580000000000000000000000000000000398a59de024fd879d7075f4412546e50fd84d45177e3b4007fffffffffffffffffffffffffffff447a19aef558387f1327e67bec40a3d64e1411fb6bd8400000800000000000000000000000000144b1b8480bb559a0d0bbf835f9ccbaa170dde8dd0b65800000007ffffffffffffffffffffffffee1c13132bd79f7485e786e0c386b1260e4a48f1d44740000000000800000000000000000000000703fd1fb41b8fc21bc0404dce9514515c3ff71874010000000000000⟩
private theorem poly745 : (p745).test ⟨0,5,6,9⟩ 292 = true := by decide +kernel
private def c745 : Splits := [(7,[514, 627, 684, 712, 726, 733, 737, 739, 740])]
private theorem oj745 : Curve.complete j745 414 p745 :=
  standalone (s := c745) (by decide +kernel)
private theorem gj745 : test .joint ⟨0,5,6,9⟩ j745 :=
  from_curve oj745 poly745 (by decide +kernel)
private def cf745 : Patch := ⟨117,403,9,[]⟩
private theorem of745 : Curve.complete f745 528 p745 :=
  transfer_sound (w := cf745) oj745 (by decide +kernel)
private theorem gf745 : test .full ⟨0,5,6,9⟩ f745 :=
  from_curve of745 poly745 (by decide +kernel)

theorem g745 : ∀ m, allowed m ⟨0,5,6,9⟩ → test m ⟨0,5,6,9⟩ (select m (Scalar.Kind.key ⟨0,5,6,9⟩))
  | .joint, _ => gj745
  | .full, _ => gf745
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
