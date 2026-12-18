import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p723 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000e5e4e2a900b3a961690849eae0f542bd93200007fffffffffffffffffffffffffffffffffffffd009a56e3d45db0bab50432be93f5c942396c000007fffffffffffffffffffffffffffffffffff8ff6188e179f9dcacd3f5020d5af5989ec3ab2b431d78000000000000000000000000000000005d70ed1e134e5bfee3eea13ae217a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffeb4a73726289e214996867f606673bf21a06b0a923f2c00000800000000000000000000000000024bda5813849d54878921a7d6160ab8b259f4d9f03cc800000007fffffffffffffffffffffffffe02d818a3a9c7287601ce8b4b0adc64af6e18509c17c00000000008000000000000000000000000287d5ed4303341d9278b1425a0786a1ebffd0826ab0000000000000⟩
private theorem poly723 : (p723).test ⟨0,5,5,3⟩ 292 = true := by decide +kernel
private def c723 : Splits := []
private theorem oj723 : Curve.complete j723 497 p723 :=
  standalone (s := c723) (by decide +kernel)
private theorem gj723 : test .joint ⟨0,5,5,3⟩ j723 :=
  from_curve oj723 poly723 (by decide +kernel)
private def cf723 : Patch := ⟨1,225,270,[(228,[764, 765, 768, 774, 786, 809, 855, 948, 1134])]⟩
private theorem of723 : Curve.complete f723 229 p723 :=
  transfer_sound (w := cf723) oj723 (by decide +kernel)
private theorem gf723 : test .full ⟨0,5,5,3⟩ f723 :=
  from_curve of723 poly723 (by decide +kernel)

theorem g723 : ∀ m, allowed m ⟨0,5,5,3⟩ → test m ⟨0,5,5,3⟩ (select m (Scalar.Kind.key ⟨0,5,5,3⟩))
  | .joint, _ => gj723
  | .full, _ => gf723
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p724 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000029fb320ae460704c838d21360a2dfc838b9600007fffffffffffffffffffffffffffffffffffff8c97fe04409ce8c82295cb37dbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffd83935b4d0b73945ea156333f450e0c9dc4b0181c958580000000000000000000000000000000181b642ee9e29f55818e063c5eb1ee50fd84d45177e3b4007fffffffffffffffffffffffffffffad1ad81816bf9b74c10f2599b46683d64e1411fb6bd8400000800000000000000000000000000091c4af7803ed010033ad724e835a68a170dde8dd0b65800000007fffffffffffffffffffffffff80d47133c5463a3869e8ad77716505a0e4a48f1d447400000000008000000000000000000000001a617ee872fa10f40144bec31fc4ae95c3ff71874010000000000000⟩
private theorem poly724 : (p724).test ⟨0,5,5,4⟩ 292 = true := by decide +kernel
private def c724 : Splits := [(147,[431, 444]),(534,[859, 862, 867, 877, 897, 938, 1020, 1184])]
private theorem oj724 : Curve.complete j724 535 p724 :=
  standalone (s := c724) (by decide +kernel)
private theorem gj724 : test .joint ⟨0,5,5,4⟩ j724 :=
  from_curve oj724 poly724 (by decide +kernel)
private def cf724 : Patch := ⟨1,309,224,[(314,[870, 880, 900, 940, 1021, 1183])]⟩
private theorem of724 : Curve.complete f724 315 p724 :=
  transfer_sound (w := cf724) oj724 (by decide +kernel)
private theorem gf724 : test .full ⟨0,5,5,4⟩ f724 :=
  from_curve of724 poly724 (by decide +kernel)

theorem g724 : ∀ m, allowed m ⟨0,5,5,4⟩ → test m ⟨0,5,5,4⟩ (select m (Scalar.Kind.key ⟨0,5,5,4⟩))
  | .joint, _ => gj724
  | .full, _ => gf724
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p725 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000028db7996189f30d6c368b4900a2dfc838b9600007fffffffffffffffffffffffffffffffffffffa9130bbdc968406d433accebfbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffc57446cefd0084f5cdaee761c090e0c9dc4b0181c9585800000000000000000000000000000001eb19be830268d6b385f4e3db2ff6e50fd84d45177e3b4007fffffffffffffffffffffffffffff985655d905e190abb5e51351559753d64e1411fb6bd84000008000000000000000000000000000b5506e6c5efc8226fda49524e292cea170dde8dd0b65800000007fffffffffffffffffffffffff61205dc8dab71cdab37aa0d0d0c0b860e4a48f1d447400000000008000000000000000000000002d2b7c091cea858f4b1f69bf3172c945c3ff71874010000000000000⟩
private theorem poly725 : (p725).test ⟨0,5,5,5⟩ 292 = true := by decide +kernel
private def c725 : Splits := [(61,[343, 352, 369, 403, 471, 539, 573, 590]),(415,[962, 964, 968, 977, 994, 1028, 1097, 1235])]
private theorem oj725 : Curve.complete j725 416 p725 :=
  standalone (s := c725) (by decide +kernel)
private theorem gj725 : test .joint ⟨0,5,5,5⟩ j725 :=
  from_curve oj725 poly725 (by decide +kernel)
private def cf725 : Patch := ⟨56,351,63,[]⟩
private theorem of725 : Curve.complete f725 414 p725 :=
  transfer_sound (w := cf725) oj725 (by decide +kernel)
private theorem gf725 : test .full ⟨0,5,5,5⟩ f725 :=
  from_curve of725 poly725 (by decide +kernel)

theorem g725 : ∀ m, allowed m ⟨0,5,5,5⟩ → test m ⟨0,5,5,5⟩ (select m (Scalar.Kind.key ⟨0,5,5,5⟩))
  | .joint, _ => gj725
  | .full, _ => gf725
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p726 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000d3e95b5c449fb20566c17f8ae0f542bd93200007fffffffffffffffffffffffffffffffffffffec84b327c61132b0cbf544e0093f5c942396c000007ffffffffffffffffffffffffffffffffffe63a72a30dc3458c906d792fd99af5989ec3ab2b431d7800000000000000000000000000000000c6d468b2778d3d5a5103215026efa1aff2c46c5d2a13c007fffffffffffffffffffffffffffffd685f13351abd74b8e3e55ada7980bf21a06b0a923f2c000008000000000000000000000000000484964759359566f42893d53c099118b259f4d9f03cc800000007fffffffffffffffffffffffffc0796e1f500d5529a9aedc0e1009790af6e18509c17c00000000008000000000000000000000001551d30decf3a8b8dc535c3e6bb5a151ebffd0826ab0000000000000⟩
private theorem poly726 : (p726).test ⟨0,5,5,6⟩ 292 = true := by decide +kernel
private def c726 : Splits := [(32,[331, 354, 399, 490, 581, 626])]
private theorem oj726 : Curve.complete j726 414 p726 :=
  standalone (s := c726) (by decide +kernel)
private theorem gj726 : test .joint ⟨0,5,5,6⟩ j726 :=
  from_curve oj726 poly726 (by decide +kernel)
private def cf726 : Patch := ⟨96,378,34,[(0,[567, 572, 575])]⟩
private theorem of726 : Curve.complete f726 481 p726 :=
  transfer_sound (w := cf726) oj726 (by decide +kernel)
private theorem gf726 : test .full ⟨0,5,5,6⟩ f726 :=
  from_curve of726 poly726 (by decide +kernel)

theorem g726 : ∀ m, allowed m ⟨0,5,5,6⟩ → test m ⟨0,5,5,6⟩ (select m (Scalar.Kind.key ⟨0,5,5,6⟩))
  | .joint, _ => gj726
  | .full, _ => gf726
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p727 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf00008000000000000000000000000000000000000000269c08ac811cb1eb431fdb440a2dfc838b9600007fffffffffffffffffffffffffffffffffffffe2092730dafeefb78484d0543bbe15bc6ac44000007ffffffffffffffffffffffffffffffffff9fea690355931c5594e1efbd5910e0c9dc4b0181c9585800000000000000000000000000000002bde0b5abcae6996a601de405b9a6e50fd84d45177e3b4007fffffffffffffffffffffffffffff6ecd515ae4257b199f90eec097f8f3d64e1411fb6bd84000008000000000000000000000000000fc67ec55151b84749192dad1a1039aa170dde8dd0b65800000007fffffffffffffffffffffffff21b836f30598e21f469e87838f781de0e4a48f1d4474000000000080000000000000000000000052bf764a70cb6ec5ded4bfb754cefea5c3ff71874010000000000000⟩
private theorem poly727 : (p727).test ⟨0,5,5,7⟩ 292 = true := by decide +kernel
private def c727 : Splits := [(16,[307, 320, 346, 399, 505]),(414,[1119, 1125, 1137, 1162, 1212, 1312])]
private theorem oj727 : Curve.complete j727 415 p727 :=
  standalone (s := c727) (by decide +kernel)
private theorem gj727 : test .joint ⟨0,5,5,7⟩ j727 :=
  from_curve oj727 poly727 (by decide +kernel)
private def cf727 : Patch := ⟨109,395,18,[]⟩
private theorem of727 : Curve.complete f727 512 p727 :=
  transfer_sound (w := cf727) oj727 (by decide +kernel)
private theorem gf727 : test .full ⟨0,5,5,7⟩ f727 :=
  from_curve of727 poly727 (by decide +kernel)

theorem g727 : ∀ m, allowed m ⟨0,5,5,7⟩ → test m ⟨0,5,5,7⟩ (select m (Scalar.Kind.key ⟨0,5,5,7⟩))
  | .joint, _ => gj727
  | .full, _ => gf727
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p728 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf00008000000000000000000000000000000000000000257c5037b55b727582fb6e9e0a2dfc838b9600007ffffffffffffffffffffffffffffffffffffffe8434ea63ca475ca529d2085bbe15bc6ac44000007ffffffffffffffffffffffffffffffffff8d257a1d81dc6805787b73eb2550e0c9dc4b0181c9585800000000000000000000000000000003274431402f257ac5cd32641afe7ee50fd84d45177e3b4007fffffffffffffffffffffffffffff5a08cf1bd34770509466dc783929c3d64e1411fb6bd840000080000000000000000000000000011ff3ab49702b059b5b89fda8003c00a170dde8dd0b65800000007fffffffffffffffffffffffff020423881b09c4c190307adceed3d0a0e4a48f1d447400000000008000000000000000000000006589736b1abbe36128af6ab3667d1955c3ff71874010000000000000⟩
private theorem poly728 : (p728).test ⟨0,5,5,8⟩ 292 = true := by decide +kernel
private def c728 : Splits := [(4,[291, 298, 313, 342, 400, 516])]
private theorem oj728 : Curve.complete j728 410 p728 :=
  standalone (s := c728) (by decide +kernel)
private theorem gj728 : test .joint ⟨0,5,5,8⟩ j728 :=
  from_curve oj728 poly728 (by decide +kernel)
private def cf728 : Patch := ⟨119,402,6,[(527,[1159, 1162, 1167, 1178, 1200, 1244, 1331])]⟩
private theorem of728 : Curve.complete f728 528 p728 :=
  transfer_sound (w := cf728) oj728 (by decide +kernel)
private theorem gf728 : test .full ⟨0,5,5,8⟩ f728 :=
  from_curve of728 poly728 (by decide +kernel)

theorem g728 : ∀ m, allowed m ⟨0,5,5,8⟩ → test m ⟨0,5,5,8⟩ (select m (Scalar.Kind.key ⟨0,5,5,8⟩))
  | .joint, _ => gj728
  | .full, _ => gf728
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p729 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000c1edd40f888bbaa9647ab52ae0f542bd93200008000000000000000000000000000000000000008ffc0e14edc8a55ec9a4694293f5c942396c000007ffffffffffffffffffffffffffffffffffd37583bd3a0c913c7406fd5da5daf5989ec3ab2b431d78000000000000000000000000000000013037e446dbcc1eb5be17a1656bc7a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffc1c16ef440cdcc828314436548c8dbf21a06b0a923f2c0000080000000000000000000000000006bd52369ee68d7960c80602a1fd1778b259f4d9f03cc800000007fffffffffffffffffffffffffa0c55ab4657e37cbf340cf676f652bcaf6e18509c17c0000000000800000000000000000000000281bd02e96e41d54262e073a7d63bc01ebffd0826ab0000000000000⟩
private theorem poly729 : (p729).test ⟨0,5,5,9⟩ 292 = true := by decide +kernel
private def c729 : Splits := []
private theorem oj729 : Curve.complete j729 408 p729 :=
  standalone (s := c729) (by decide +kernel)
private theorem gj729 : test .joint ⟨0,5,5,9⟩ j729 :=
  from_curve oj729 poly729 (by decide +kernel)
private def cf729 : Patch := ⟨126,404,2,[(0,[606])]⟩
private theorem of729 : Curve.complete f729 537 p729 :=
  transfer_sound (w := cf729) oj729 (by decide +kernel)
private theorem gf729 : test .full ⟨0,5,5,9⟩ f729 :=
  from_curve of729 poly729 (by decide +kernel)

theorem g729 : ∀ m, allowed m ⟨0,5,5,9⟩ → test m ⟨0,5,5,9⟩ (select m (Scalar.Kind.key ⟨0,5,5,9⟩))
  | .joint, _ => gj729
  | .full, _ => gf729
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p736 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002e3dc23cac8930190121be790a2dfc838b9600007fffffffffffffffffffffffffffffffffffff1f7a18eed7826940a62c5965bbbe15bc6ac44000008000000000000000000000000000000000020fe150f0126abc2889c020094d0e0c9dc4b0181c95857ffffffffffffffffffffffffffffffffe42645a89ec79b669abd7381b9aee50fd84d45177e3b4007fffffffffffffffffffffffffffffff62ade68d26999077a28b07418953d64e1411fb6bd8400000800000000000000000000000000004c801b0d829cf43b70bbeaca0d124a170dde8dd0b65800000007fffffffffffffffffffffffffff15dff4fc81ff93c856dfe7de31c9a0e4a48f1d447400000000007fffffffffffffffffffffffc725ebd54844e2ac235402004a3254e5c3ff71874010000000000000⟩
private theorem poly736 : (p736).test ⟨0,5,6,0⟩ 292 = true := by decide +kernel
private def c736 : Splits := []
private theorem oj736 : Curve.complete j736 703 p736 :=
  standalone (s := c736) (by decide +kernel)
private theorem gj736 : test .joint ⟨0,5,6,0⟩ j736 :=
  from_curve oj736 poly736 (by decide +kernel)
private theorem of736 : Curve.complete f736 703 p736 :=
  oj736
private theorem gf736 : test .full ⟨0,5,6,0⟩ f736 :=
  from_curve of736 poly736 (by decide +kernel)

theorem g736 : ∀ m, allowed m ⟨0,5,6,0⟩ → test m ⟨0,5,6,0⟩ (select m (Scalar.Kind.key ⟨0,5,6,0⟩))
  | .joint, _ => gj736
  | .full, _ => gf736
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
