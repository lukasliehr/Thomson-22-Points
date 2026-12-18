import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p597 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002917cb377f7b6ee14665c9e50a2dfc838b9600007fffffffffffffffffffffffffffffffffffffa444b9ed0f5561603d1037ed9bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffc7c3230c1b6be3b9a0c237ddef10e0c9dc4b0181c9585800000000000000000000000000000001e31bcd7770cfab374fc5d3ca4e06e50fd84d45177e3b4007fffffffffffffffffffffffffffff99208906d2f2bdb42bf9f70543b143d64e1411fb6bd84000008000000000000000000000000000b41e20621e81af485269bd6d483a7aa170dde8dd0b65800000007fffffffffffffffffffffffff61af3cb34db7ccf62ec4a0fae6852960e4a48f1d44740000000000800000000000000000000000353f1a999fdde16a01a57a91c04cb835c3ff71874010000000000000⟩
private theorem poly597 : (p597).test ⟨0,4,5,5⟩ 292 = true := by decide +kernel
private def c597 : Splits := [(33,[489, 580, 625, 648, 659, 665, 668])]
private theorem oj597 : Curve.complete j597 406 p597 :=
  standalone (s := c597) (by decide +kernel)
private theorem gj597 : test .joint ⟨0,4,5,5⟩ j597 :=
  from_curve oj597 poly597 (by decide +kernel)
private def cf597 : Patch := ⟨96,369,35,[(470,[1053, 1060, 1074, 1103, 1161, 1276])]⟩
private theorem of597 : Curve.complete f597 471 p597 :=
  transfer_sound (w := cf597) oj597 (by decide +kernel)
private theorem gf597 : test .full ⟨0,4,5,5⟩ f597 :=
  from_curve of597 poly597 (by decide +kernel)

theorem g597 : ∀ m, allowed m ⟨0,4,5,5⟩ → test m ⟨0,4,5,5⟩ (select m (Scalar.Kind.key ⟨0,4,5,5⟩))
  | .joint, _ => gj597
  | .full, _ => gf597
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p598 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000027f812c2b3ba2f6b86415d3f0a2dfc838b9600007fffffffffffffffffffffffffffffffffffffc0bfc7a69820b9055db539a1bbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffb4fe342647b52f69845bbc0bbb50e0c9dc4b0181c95858000000000000000000000000000000024c7f490bd50e8c92bcda53df92dee50fd84d45177e3b4007fffffffffffffffffffffffffffff845c06c7c214b2eb20cfe4bce4e213d64e1411fb6bd84000008000000000000000000000000000d7a9df567991306f1c60e043a772e0a170dde8dd0b65800000007fffffffffffffffffffffffff41fb29486328af987856945445e0dc20e4a48f1d44740000000000800000000000000000000000480917ba49ce56054b80258dd1fad2e5c3ff71874010000000000000⟩
private theorem poly598 : (p598).test ⟨0,4,5,6⟩ 292 = true := by decide +kernel
private def c598 : Splits := [(13,[293, 296, 303, 317, 344, 398, 506]),(408,[1140, 1165, 1214, 1313])]
private theorem oj598 : Curve.complete j598 409 p598 :=
  standalone (s := c598) (by decide +kernel)
private theorem gj598 : test .joint ⟨0,4,5,6⟩ j598 :=
  from_curve oj598 poly598 (by decide +kernel)
private def cf598 : Patch := ⟨110,392,15,[(0,[585, 599, 606, 610])]⟩
private theorem of598 : Curve.complete f598 509 p598 :=
  transfer_sound (w := cf598) oj598 (by decide +kernel)
private theorem gf598 : test .full ⟨0,4,5,6⟩ f598 :=
  from_curve of598 poly598 (by decide +kernel)

theorem g598 : ∀ m, allowed m ⟨0,4,5,6⟩ → test m ⟨0,4,5,6⟩ (select m (Scalar.Kind.key ⟨0,4,5,6⟩))
  | .joint, _ => gj598
  | .full, _ => gf598
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p599 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000cf2c8c4a2a84ffc975efaddae0f542bd93200007ffffffffffffffffffffffffffffffffffffff468f1cab5a4058e2a1e13c7493f5c942396c000007ffffffffffffffffffffffffffffffffffe0bdc1c026aa290877fc6abdd7daf5989ec3ab2b431d7800000000000000000000000000000000e74b96e01319cf4f634f9bfc47e7a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffcfdd2c2d90678d60b1e1f0d182064bf21a06b0a923f2c00000800000000000000000000000000053bc8a18f18ae5dca21d565e0239178b259f4d9f03cc800000007fffffffffffffffffffffffffb617b1f47d88861395f82d39e1beda4af6e18509c17c00000000008000000000000000000000001e465c48fbea438adc739ad8a1384f31ebffd0826ab0000000000000⟩
private theorem poly599 : (p599).test ⟨0,4,5,7⟩ 292 = true := by decide +kernel
private def c599 : Splits := [(2,[519, 638, 698, 728, 743])]
private theorem oj599 : Curve.complete j599 406 p599 :=
  standalone (s := c599) (by decide +kernel)
private theorem gj599 : test .joint ⟨0,4,5,7⟩ j599 :=
  from_curve oj599 poly599 (by decide +kernel)
private def cf599 : Patch := ⟨121,400,4,[(0,[599, 619, 629, 634, 636, 637, 638]),(526,[1166, 1169, 1174, 1185, 1206, 1249, 1335])]⟩
private theorem of599 : Curve.complete f599 527 p599 :=
  transfer_sound (w := cf599) oj599 (by decide +kernel)
private theorem gf599 : test .full ⟨0,4,5,7⟩ f599 :=
  from_curve of599 poly599 (by decide +kernel)

theorem g599 : ∀ m, allowed m ⟨0,4,5,7⟩ → test m ⟨0,4,5,7⟩ (select m (Scalar.Kind.key ⟨0,4,5,7⟩))
  | .joint, _ => gj599
  | .full, _ => gf599
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p600 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000025b8a1d91c37b08005f883f30a2dfc838b9600007ffffffffffffffffffffffffffffffffffffff9b5e319a9b7684f9eff3d09fbbe15bc6ac44000007ffffffffffffffffffffffffffffffffff8f74565aa047c6c94b8ec46753d0e0c9dc4b0181c95858000000000000000000000000000000031f4640349d8c4f499703540a1c8ee50fd84d45177e3b4007fffffffffffffffffffffffffffff5ad30249a0589d590a7bc02c2743b3d64e1411fb6bd840000080000000000000000000000000011ec15d3f2fb032bcb04f25f065e3aca170dde8dd0b65800000007fffffffffffffffffffffffff029302728e0a74dd0b7a7b07049841a0e4a48f1d447400000000008000000000000000000000006d9d11fb9daf3f3bdf357b85f5570845c3ff71874010000000000000⟩
private theorem poly600 : (p600).test ⟨0,4,5,8⟩ 292 = true := by decide +kernel
private def c600 : Splits := [(0,[532, 658, 721, 752, 768, 776, 780, 782, 783]),(404,[1189, 1192, 1197, 1207, 1227, 1268, 1349])]
private theorem oj600 : Curve.complete j600 405 p600 :=
  standalone (s := c600) (by decide +kernel)
private theorem gj600 : test .joint ⟨0,4,5,8⟩ j600 :=
  from_curve oj600 poly600 (by decide +kernel)
private def cf600 : Patch := ⟨130,401,2,[(0,[609, 632, 644, 650, 653])]⟩
private theorem of600 : Curve.complete f600 538 p600 :=
  transfer_sound (w := cf600) oj600 (by decide +kernel)
private theorem gf600 : test .full ⟨0,4,5,8⟩ f600 :=
  from_curve of600 poly600 (by decide +kernel)

theorem g600 : ∀ m, allowed m ⟨0,4,5,8⟩ → test m ⟨0,4,5,8⟩ (select m (Scalar.Kind.key ⟨0,4,5,8⟩))
  | .joint, _ => gj600
  | .full, _ => gf600
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p608 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000f7e069f5bcc7a0bd6b4f144ae0f542bd93200007fffffffffffffffffffffffffffffffffffffb38e97b4b47a83668aab4177c93f5c942396c00000800000000000000000000000000000000000bc4506eb530ae2cc93a70d4411af5989ec3ab2b431d77fffffffffffffffffffffffffffffffff40d7189af0f7aa376da21259d3fa1aff2c46c5d2a13c00800000000000000000000000000000000ef5b17367ecdda4927a3e65366bf21a06b0a923f2c0000080000000000000000000000000000131e68cdd3a5421ae9af7a70228458b259f4d9f03cc800000007fffffffffffffffffffffffffffe194f5252b8fe5168af55b5152138af6e18509c17c00000000007fffffffffffffffffffffffefbdd8cc9912bf82489e064648596bf1ebffd0826ab0000000000000⟩
private theorem poly608 : (p608).test ⟨0,4,6,0⟩ 292 = true := by decide +kernel
private def c608 : Splits := [(699,[702, 705, 712, 726, 754, 809, 920])]
private theorem oj608 : Curve.complete j608 700 p608 :=
  standalone (s := c608) (by decide +kernel)
private theorem gj608 : test .joint ⟨0,4,6,0⟩ j608 :=
  from_curve oj608 poly608 (by decide +kernel)
private theorem of608 : Curve.complete f608 700 p608 :=
  oj608
private theorem gf608 : test .full ⟨0,4,6,0⟩ f608 :=
  from_curve of608 poly608 (by decide +kernel)

theorem g608 : ∀ m, allowed m ⟨0,4,6,0⟩ → test m ⟨0,4,6,0⟩ (select m (Scalar.Kind.key ⟨0,4,6,0⟩))
  | .joint, _ => gj608
  | .full, _ => gf608
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p609 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002d5a5b6947a42eadc3fa67280a2dfc838b9600007fffffffffffffffffffffffffffffffffffff3726d4d7a63ae1d8c0a6c61b7bbe15bc6ac440000080000000000000000000000000000000000108802664bdb56363f48d6aa8f90e0c9dc4b0181c9585800000000000000000000000000000000458bd031716d5145d1a2e3861c96e50fd84d45177e3b4007fffffffffffffffffffffffffffffeb685ed54959bbcfe28d5c72d0d413d64e1411fb6bd840000080000000000000000000000000002721729af2be7d8bd5c809cb65b136a170dde8dd0b65800000007fffffffffffffffffffffffffdff0ab7484f392518d32d36b5351ed60e4a48f1d447400000000007fffffffffffffffffffffffe20387867528b32223b4bdceeaba5e85c3ff71874010000000000000⟩
private theorem poly609 : (p609).test ⟨0,4,6,1⟩ 292 = true := by decide +kernel
private def c609 : Splits := [(403,[635, 638, 645, 658, 684, 736, 841, 1051])]
private theorem oj609 : Curve.complete j609 404 p609 :=
  standalone (s := c609) (by decide +kernel)
private theorem gj609 : test .joint ⟨0,4,6,1⟩ j609 :=
  from_curve oj609 poly609 (by decide +kernel)
private def cf609 : Patch := ⟨1,170,234,[]⟩
private theorem of609 : Curve.complete f609 171 p609 :=
  transfer_sound (w := cf609) oj609 (by decide +kernel)
private theorem gf609 : test .full ⟨0,4,6,1⟩ f609 :=
  from_curve of609 poly609 (by decide +kernel)

theorem g609 : ∀ m, allowed m ⟨0,4,6,1⟩ → test m ⟨0,4,6,1⟩ (select m (Scalar.Kind.key ⟨0,4,6,1⟩))
  | .joint, _ => gj609
  | .full, _ => gf609
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p610 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002c3aa2f47be2ef3803d5fa820a2dfc838b9600007fffffffffffffffffffffffffffffffffffff53a1e2912f06397de14bc7cf9bbe15bc6ac44000007fffffffffffffffffffffffffffffffffffdc313807824a1e622e25ad85bd0e0c9dc4b0181c9585800000000000000000000000000000000aeef4bc5d5ac32a13eb7639b616ee50fd84d45177e3b4007fffffffffffffffffffffffffffffd6a3dc96387bb106d7634a2a7204e3d64e1411fb6bd840000080000000000000000000000000004aad318f4dcdfeb29fbf2ca1c4e99ca170dde8dd0b65800000007fffffffffffffffffffffffffc03c98099a6474f3d6c4c6c4b2ada020e4a48f1d447400000000007ffffffffffffffffffffffff4cd84a71f1927bd6d8f68cafc687935c3ff71874010000000000000⟩
private theorem poly610 : (p610).test ⟨0,4,6,2⟩ 292 = true := by decide +kernel
private def c610 : Splits := []
private theorem oj610 : Curve.complete j610 426 p610 :=
  standalone (s := c610) (by decide +kernel)
private theorem gj610 : test .joint ⟨0,4,6,2⟩ j610 :=
  from_curve oj610 poly610 (by decide +kernel)
private def cf610 : Patch := ⟨1,165,259,[(168,[685, 688, 694, 707, 733, 785, 888, 1094])]⟩
private theorem of610 : Curve.complete f610 169 p610 :=
  transfer_sound (w := cf610) oj610 (by decide +kernel)
private theorem gf610 : test .full ⟨0,4,6,2⟩ f610 :=
  from_curve of610 poly610 (by decide +kernel)

theorem g610 : ∀ m, allowed m ⟨0,4,6,2⟩ → test m ⟨0,4,6,2⟩ (select m (Scalar.Kind.key ⟨0,4,6,2⟩))
  | .joint, _ => gj610
  | .full, _ => gf610
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p611 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000e5e4e2a900b3a961690849eae0f542bd93200007fffffffffffffffffffffffffffffffffffffd009a56e3d45db0bab50432be93f5c942396c000007fffffffffffffffffffffffffffffffffff8ff6188e179f9dcacd3f5020d5af5989ec3ab2b431d78000000000000000000000000000000005d70ed1e134e5bfee3eea13ae217a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffeb4a73726289e214996867f606673bf21a06b0a923f2c00000800000000000000000000000000024bda5813849d54878921a7d6160ab8b259f4d9f03cc800000007fffffffffffffffffffffffffe02d818a3a9c7287601ce8b4b0adc64af6e18509c17c00000000008000000000000000000000000287d5ed4303341d9278b1425a0786a1ebffd0826ab0000000000000⟩
private theorem poly611 : (p611).test ⟨0,4,6,3⟩ 292 = true := by decide +kernel
private def c611 : Splits := []
private theorem oj611 : Curve.complete j611 497 p611 :=
  standalone (s := c611) (by decide +kernel)
private theorem gj611 : test .joint ⟨0,4,6,3⟩ j611 :=
  from_curve oj611 poly611 (by decide +kernel)
private def cf611 : Patch := ⟨1,225,270,[(228,[764, 765, 768, 774, 786, 809, 855, 948, 1134])]⟩
private theorem of611 : Curve.complete f611 229 p611 :=
  transfer_sound (w := cf611) oj611 (by decide +kernel)
private theorem gf611 : test .full ⟨0,4,6,3⟩ f611 :=
  from_curve of611 poly611 (by decide +kernel)

theorem g611 : ∀ m, allowed m ⟨0,4,6,3⟩ → test m ⟨0,4,6,3⟩ (select m (Scalar.Kind.key ⟨0,4,6,3⟩))
  | .joint, _ => gj611
  | .full, _ => gf611
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
