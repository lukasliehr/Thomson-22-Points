import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p612 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000029fb320ae460704c838d21360a2dfc838b9600007fffffffffffffffffffffffffffffffffffff8c97fe04409ce8c82295cb37dbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffd83935b4d0b73945ea156333f450e0c9dc4b0181c958580000000000000000000000000000000181b642ee9e29f55818e063c5eb1ee50fd84d45177e3b4007fffffffffffffffffffffffffffffad1ad81816bf9b74c10f2599b46683d64e1411fb6bd8400000800000000000000000000000000091c4af7803ed010033ad724e835a68a170dde8dd0b65800000007fffffffffffffffffffffffff80d47133c5463a3869e8ad77716505a0e4a48f1d447400000000008000000000000000000000001a617ee872fa10f40144bec31fc4ae95c3ff71874010000000000000⟩
private theorem poly612 : (p612).test ⟨0,4,6,4⟩ 292 = true := by decide +kernel
private def c612 : Splits := [(147,[431, 444]),(534,[859, 862, 867, 877, 897, 938, 1020, 1184])]
private theorem oj612 : Curve.complete j612 535 p612 :=
  standalone (s := c612) (by decide +kernel)
private theorem gj612 : test .joint ⟨0,4,6,4⟩ j612 :=
  from_curve oj612 poly612 (by decide +kernel)
private def cf612 : Patch := ⟨1,309,224,[(314,[870, 880, 900, 940, 1021, 1183])]⟩
private theorem of612 : Curve.complete f612 315 p612 :=
  transfer_sound (w := cf612) oj612 (by decide +kernel)
private theorem gf612 : test .full ⟨0,4,6,4⟩ f612 :=
  from_curve of612 poly612 (by decide +kernel)

theorem g612 : ∀ m, allowed m ⟨0,4,6,4⟩ → test m ⟨0,4,6,4⟩ (select m (Scalar.Kind.key ⟨0,4,6,4⟩))
  | .joint, _ => gj612
  | .full, _ => gf612
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p613 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000028db7996189f30d6c368b4900a2dfc838b9600007fffffffffffffffffffffffffffffffffffffa9130bbdc968406d433accebfbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffc57446cefd0084f5cdaee761c090e0c9dc4b0181c9585800000000000000000000000000000001eb19be830268d6b385f4e3db2ff6e50fd84d45177e3b4007fffffffffffffffffffffffffffff985655d905e190abb5e51351559753d64e1411fb6bd84000008000000000000000000000000000b5506e6c5efc8226fda49524e292cea170dde8dd0b65800000007fffffffffffffffffffffffff61205dc8dab71cdab37aa0d0d0c0b860e4a48f1d447400000000008000000000000000000000002d2b7c091cea858f4b1f69bf3172c945c3ff71874010000000000000⟩
private theorem poly613 : (p613).test ⟨0,4,6,5⟩ 292 = true := by decide +kernel
private def c613 : Splits := [(61,[343, 352, 369, 403, 471, 539, 573, 590]),(415,[962, 964, 968, 977, 994, 1028, 1097, 1235])]
private theorem oj613 : Curve.complete j613 416 p613 :=
  standalone (s := c613) (by decide +kernel)
private theorem gj613 : test .joint ⟨0,4,6,5⟩ j613 :=
  from_curve oj613 poly613 (by decide +kernel)
private def cf613 : Patch := ⟨56,351,63,[]⟩
private theorem of613 : Curve.complete f613 414 p613 :=
  transfer_sound (w := cf613) oj613 (by decide +kernel)
private theorem gf613 : test .full ⟨0,4,6,5⟩ f613 :=
  from_curve of613 poly613 (by decide +kernel)

theorem g613 : ∀ m, allowed m ⟨0,4,6,5⟩ → test m ⟨0,4,6,5⟩ (select m (Scalar.Kind.key ⟨0,4,6,5⟩))
  | .joint, _ => gj613
  | .full, _ => gf613
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p614 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000d3e95b5c449fb20566c17f8ae0f542bd93200007fffffffffffffffffffffffffffffffffffffec84b327c61132b0cbf544e0093f5c942396c000007ffffffffffffffffffffffffffffffffffe63a72a30dc3458c906d792fd99af5989ec3ab2b431d7800000000000000000000000000000000c6d468b2778d3d5a5103215026efa1aff2c46c5d2a13c007fffffffffffffffffffffffffffffd685f13351abd74b8e3e55ada7980bf21a06b0a923f2c000008000000000000000000000000000484964759359566f42893d53c099118b259f4d9f03cc800000007fffffffffffffffffffffffffc0796e1f500d5529a9aedc0e1009790af6e18509c17c00000000008000000000000000000000001551d30decf3a8b8dc535c3e6bb5a151ebffd0826ab0000000000000⟩
private theorem poly614 : (p614).test ⟨0,4,6,6⟩ 292 = true := by decide +kernel
private def c614 : Splits := [(32,[331, 354, 399, 490, 581, 626])]
private theorem oj614 : Curve.complete j614 414 p614 :=
  standalone (s := c614) (by decide +kernel)
private theorem gj614 : test .joint ⟨0,4,6,6⟩ j614 :=
  from_curve oj614 poly614 (by decide +kernel)
private def cf614 : Patch := ⟨96,378,34,[(0,[567, 572, 575])]⟩
private theorem of614 : Curve.complete f614 481 p614 :=
  transfer_sound (w := cf614) oj614 (by decide +kernel)
private theorem gf614 : test .full ⟨0,4,6,6⟩ f614 :=
  from_curve of614 poly614 (by decide +kernel)

theorem g614 : ∀ m, allowed m ⟨0,4,6,6⟩ → test m ⟨0,4,6,6⟩ (select m (Scalar.Kind.key ⟨0,4,6,6⟩))
  | .joint, _ => gj614
  | .full, _ => gf614
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p615 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf00008000000000000000000000000000000000000000269c08ac811cb1eb431fdb440a2dfc838b9600007fffffffffffffffffffffffffffffffffffffe2092730dafeefb78484d0543bbe15bc6ac44000007ffffffffffffffffffffffffffffffffff9fea690355931c5594e1efbd5910e0c9dc4b0181c9585800000000000000000000000000000002bde0b5abcae6996a601de405b9a6e50fd84d45177e3b4007fffffffffffffffffffffffffffff6ecd515ae4257b199f90eec097f8f3d64e1411fb6bd84000008000000000000000000000000000fc67ec55151b84749192dad1a1039aa170dde8dd0b65800000007fffffffffffffffffffffffff21b836f30598e21f469e87838f781de0e4a48f1d4474000000000080000000000000000000000052bf764a70cb6ec5ded4bfb754cefea5c3ff71874010000000000000⟩
private theorem poly615 : (p615).test ⟨0,4,6,7⟩ 292 = true := by decide +kernel
private def c615 : Splits := [(16,[307, 320, 346, 399, 505]),(414,[1119, 1125, 1137, 1162, 1212, 1312])]
private theorem oj615 : Curve.complete j615 415 p615 :=
  standalone (s := c615) (by decide +kernel)
private theorem gj615 : test .joint ⟨0,4,6,7⟩ j615 :=
  from_curve oj615 poly615 (by decide +kernel)
private def cf615 : Patch := ⟨109,395,18,[]⟩
private theorem of615 : Curve.complete f615 512 p615 :=
  transfer_sound (w := cf615) oj615 (by decide +kernel)
private theorem gf615 : test .full ⟨0,4,6,7⟩ f615 :=
  from_curve of615 poly615 (by decide +kernel)

theorem g615 : ∀ m, allowed m ⟨0,4,6,7⟩ → test m ⟨0,4,6,7⟩ (select m (Scalar.Kind.key ⟨0,4,6,7⟩))
  | .joint, _ => gj615
  | .full, _ => gf615
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p616 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf00008000000000000000000000000000000000000000257c5037b55b727582fb6e9e0a2dfc838b9600007ffffffffffffffffffffffffffffffffffffffe8434ea63ca475ca529d2085bbe15bc6ac44000007ffffffffffffffffffffffffffffffffff8d257a1d81dc6805787b73eb2550e0c9dc4b0181c9585800000000000000000000000000000003274431402f257ac5cd32641afe7ee50fd84d45177e3b4007fffffffffffffffffffffffffffff5a08cf1bd34770509466dc783929c3d64e1411fb6bd840000080000000000000000000000000011ff3ab49702b059b5b89fda8003c00a170dde8dd0b65800000007fffffffffffffffffffffffff020423881b09c4c190307adceed3d0a0e4a48f1d447400000000008000000000000000000000006589736b1abbe36128af6ab3667d1955c3ff71874010000000000000⟩
private theorem poly616 : (p616).test ⟨0,4,6,8⟩ 292 = true := by decide +kernel
private def c616 : Splits := [(4,[291, 298, 313, 342, 400, 516])]
private theorem oj616 : Curve.complete j616 410 p616 :=
  standalone (s := c616) (by decide +kernel)
private theorem gj616 : test .joint ⟨0,4,6,8⟩ j616 :=
  from_curve oj616 poly616 (by decide +kernel)
private def cf616 : Patch := ⟨119,402,6,[(527,[1159, 1162, 1167, 1178, 1200, 1244, 1331])]⟩
private theorem of616 : Curve.complete f616 528 p616 :=
  transfer_sound (w := cf616) oj616 (by decide +kernel)
private theorem gf616 : test .full ⟨0,4,6,8⟩ f616 :=
  from_curve of616 poly616 (by decide +kernel)

theorem g616 : ∀ m, allowed m ⟨0,4,6,8⟩ → test m ⟨0,4,6,8⟩ (select m (Scalar.Kind.key ⟨0,4,6,8⟩))
  | .joint, _ => gj616
  | .full, _ => gf616
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p720 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000f7e069f5bcc7a0bd6b4f144ae0f542bd93200007fffffffffffffffffffffffffffffffffffffb38e97b4b47a83668aab4177c93f5c942396c00000800000000000000000000000000000000000bc4506eb530ae2cc93a70d4411af5989ec3ab2b431d77fffffffffffffffffffffffffffffffff40d7189af0f7aa376da21259d3fa1aff2c46c5d2a13c00800000000000000000000000000000000ef5b17367ecdda4927a3e65366bf21a06b0a923f2c0000080000000000000000000000000000131e68cdd3a5421ae9af7a70228458b259f4d9f03cc800000007fffffffffffffffffffffffffffe194f5252b8fe5168af55b5152138af6e18509c17c00000000007fffffffffffffffffffffffefbdd8cc9912bf82489e064648596bf1ebffd0826ab0000000000000⟩
private theorem poly720 : (p720).test ⟨0,5,5,0⟩ 292 = true := by decide +kernel
private def c720 : Splits := [(699,[702, 705, 712, 726, 754, 809, 920])]
private theorem oj720 : Curve.complete j720 700 p720 :=
  standalone (s := c720) (by decide +kernel)
private theorem gj720 : test .joint ⟨0,5,5,0⟩ j720 :=
  from_curve oj720 poly720 (by decide +kernel)
private theorem of720 : Curve.complete f720 700 p720 :=
  oj720
private theorem gf720 : test .full ⟨0,5,5,0⟩ f720 :=
  from_curve of720 poly720 (by decide +kernel)

theorem g720 : ∀ m, allowed m ⟨0,5,5,0⟩ → test m ⟨0,5,5,0⟩ (select m (Scalar.Kind.key ⟨0,5,5,0⟩))
  | .joint, _ => gj720
  | .full, _ => gf720
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p721 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002d5a5b6947a42eadc3fa67280a2dfc838b9600007fffffffffffffffffffffffffffffffffffff3726d4d7a63ae1d8c0a6c61b7bbe15bc6ac440000080000000000000000000000000000000000108802664bdb56363f48d6aa8f90e0c9dc4b0181c9585800000000000000000000000000000000458bd031716d5145d1a2e3861c96e50fd84d45177e3b4007fffffffffffffffffffffffffffffeb685ed54959bbcfe28d5c72d0d413d64e1411fb6bd840000080000000000000000000000000002721729af2be7d8bd5c809cb65b136a170dde8dd0b65800000007fffffffffffffffffffffffffdff0ab7484f392518d32d36b5351ed60e4a48f1d447400000000007fffffffffffffffffffffffe20387867528b32223b4bdceeaba5e85c3ff71874010000000000000⟩
private theorem poly721 : (p721).test ⟨0,5,5,1⟩ 292 = true := by decide +kernel
private def c721 : Splits := [(403,[635, 638, 645, 658, 684, 736, 841, 1051])]
private theorem oj721 : Curve.complete j721 404 p721 :=
  standalone (s := c721) (by decide +kernel)
private theorem gj721 : test .joint ⟨0,5,5,1⟩ j721 :=
  from_curve oj721 poly721 (by decide +kernel)
private def cf721 : Patch := ⟨1,170,234,[]⟩
private theorem of721 : Curve.complete f721 171 p721 :=
  transfer_sound (w := cf721) oj721 (by decide +kernel)
private theorem gf721 : test .full ⟨0,5,5,1⟩ f721 :=
  from_curve of721 poly721 (by decide +kernel)

theorem g721 : ∀ m, allowed m ⟨0,5,5,1⟩ → test m ⟨0,5,5,1⟩ (select m (Scalar.Kind.key ⟨0,5,5,1⟩))
  | .joint, _ => gj721
  | .full, _ => gf721
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p722 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002c3aa2f47be2ef3803d5fa820a2dfc838b9600007fffffffffffffffffffffffffffffffffffff53a1e2912f06397de14bc7cf9bbe15bc6ac44000007fffffffffffffffffffffffffffffffffffdc313807824a1e622e25ad85bd0e0c9dc4b0181c9585800000000000000000000000000000000aeef4bc5d5ac32a13eb7639b616ee50fd84d45177e3b4007fffffffffffffffffffffffffffffd6a3dc96387bb106d7634a2a7204e3d64e1411fb6bd840000080000000000000000000000000004aad318f4dcdfeb29fbf2ca1c4e99ca170dde8dd0b65800000007fffffffffffffffffffffffffc03c98099a6474f3d6c4c6c4b2ada020e4a48f1d447400000000007ffffffffffffffffffffffff4cd84a71f1927bd6d8f68cafc687935c3ff71874010000000000000⟩
private theorem poly722 : (p722).test ⟨0,5,5,2⟩ 292 = true := by decide +kernel
private def c722 : Splits := []
private theorem oj722 : Curve.complete j722 426 p722 :=
  standalone (s := c722) (by decide +kernel)
private theorem gj722 : test .joint ⟨0,5,5,2⟩ j722 :=
  from_curve oj722 poly722 (by decide +kernel)
private def cf722 : Patch := ⟨1,165,259,[(168,[685, 688, 694, 707, 733, 785, 888, 1094])]⟩
private theorem of722 : Curve.complete f722 169 p722 :=
  transfer_sound (w := cf722) oj722 (by decide +kernel)
private theorem gf722 : test .full ⟨0,5,5,2⟩ f722 :=
  from_curve of722 poly722 (by decide +kernel)

theorem g722 : ∀ m, allowed m ⟨0,5,5,2⟩ → test m ⟨0,5,5,2⟩ (select m (Scalar.Kind.key ⟨0,5,5,2⟩))
  | .joint, _ => gj722
  | .full, _ => gf722
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
