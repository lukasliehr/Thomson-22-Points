import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p582 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf00008000000000000000000000000000000000000000283464641a966d76093e72940a2dfc838b9600007fffffffffffffffffffffffffffffffffffffbbf175d5de0dd9f8578aa4a35bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffb74d106366208e2d576f0c87e9d0e0c9dc4b0181c9585800000000000000000000000000000002448158004375611686ab43ceb0eee50fd84d45177e3b4007fffffffffffffffffffffffffffff852639f58f25dff396e4c870d2fc03d64e1411fb6bd84000008000000000000000000000000000d677914c39165d907126088c0d1a8ca170dde8dd0b65800000007fffffffffffffffffffffffff428a0832d6295fb3f3a0947e5ba54d20e4a48f1d44740000000000800000000000000000000000501cb64accc1b1e00206366060d4c1d5c3ff71874010000000000000⟩
private theorem poly582 : (p582).test ⟨0,4,4,6⟩ 292 = true := by decide +kernel
private def c582 : Splits := [(400,[1172, 1175, 1180, 1191, 1212, 1255, 1340])]
private theorem oj582 : Curve.complete j582 401 p582 :=
  standalone (s := c582) (by decide +kernel)
private theorem gj582 : test .joint ⟨0,4,4,6⟩ j582 :=
  from_curve oj582 poly582 (by decide +kernel)
private def cf582 : Patch := ⟨126,397,2,[(528,[1215, 1257, 1340])]⟩
private theorem of582 : Curve.complete f582 529 p582 :=
  transfer_sound (w := cf582) oj582 (by decide +kernel)
private theorem gf582 : test .full ⟨0,4,4,6⟩ f582 :=
  from_curve of582 poly582 (by decide +kernel)

theorem g582 : ∀ m, allowed m ⟨0,4,4,6⟩ → test m ⟨0,4,4,6⟩ (select m (Scalar.Kind.key ⟨0,4,4,6⟩))
  | .joint, _ => gj582
  | .full, _ => gf582
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p583 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002714abef4ed52e00491a05ee0a2dfc838b9600007fffffffffffffffffffffffffffffffffffffd86c838f66d9319d782fa6577bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffa488217d9269d9dd3b0890b5b610e0c9dc4b0181c9585800000000000000000000000000000002ade4d394a7b44271f3bfc3e3f5c6e50fd84d45177e3b4007fffffffffffffffffffffffffffff7061b7b67e47d52a8bbab628742cd3d64e1411fb6bd84000008000000000000000000000000000fa0350409425deb73b1d2b626c52f2a170dde8dd0b65800000007fffffffffffffffffffffffff22d5f4c7eb9a42563d3287d7bb00ffe0e4a48f1d4474000000000080000000000000000000000062e6b36b76b2267b4be0e15c7282dc85c3ff71874010000000000000⟩
private theorem poly583 : (p583).test ⟨0,4,4,7⟩ 292 = true := by decide +kernel
private def c583 : Splits := [(0,[538, 668, 733, 765, 781])]
private theorem oj583 : Curve.complete j583 404 p583 :=
  standalone (s := c583) (by decide +kernel)
private theorem gj583 : test .joint ⟨0,4,4,7⟩ j583 :=
  from_curve oj583 poly583 (by decide +kernel)
private def cf583 : Patch := ⟨134,400,2,[(0,[613, 639, 652])]⟩
private theorem of583 : Curve.complete f583 540 p583 :=
  transfer_sound (w := cf583) oj583 (by decide +kernel)
private theorem gf583 : test .full ⟨0,4,4,7⟩ f583 :=
  from_curve of583 poly583 (by decide +kernel)

theorem g583 : ∀ m, allowed m ⟨0,4,4,7⟩ → test m ⟨0,4,4,7⟩ (select m (Scalar.Kind.key ⟨0,4,4,7⟩))
  | .joint, _ => gj583
  | .full, _ => gf583
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p584 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000ca6fbd38106a4d8d851ddc2ae0f542bd93200007ffffffffffffffffffffffffffffffffffffffc4d306da536d86b8846e2ae893f5c942396c000007ffffffffffffffffffffffffffffffffffdb4110dd3f910c845f8b5c4bd61af5989ec3ab2b431d780000000000000000000000000000000107c2c50daea66144759c16a868dfa1aff2c46c5d2a13c007fffffffffffffffffffffffffffffc9346727cf234375d5858bf55c748bf21a06b0a923f2c0000080000000000000000000000000005f2fafbc4fbc754a01b16f6843d91d8b259f4d9f03cc800000007fffffffffffffffffffffffffabb5f5c9ab03b6fd82417e65b3743b8af6e18509c17c0000000000800000000000000000000000273ae5840ae0de5cdc93d972d6bafd11ebffd0826ab0000000000000⟩
private theorem poly584 : (p584).test ⟨0,4,4,8⟩ 292 = true := by decide +kernel
private def c584 : Splits := [(0,[548, 682, 749, 783, 800, 808, 812])]
private theorem oj584 : Curve.complete j584 404 p584 :=
  standalone (s := c584) (by decide +kernel)
private theorem gj584 : test .joint ⟨0,4,4,8⟩ j584 :=
  from_curve oj584 poly584 (by decide +kernel)
private def cf584 : Patch := ⟨140,400,2,[(0,[621, 650, 664, 671, 675])]⟩
private theorem of584 : Curve.complete f584 546 p584 :=
  transfer_sound (w := cf584) oj584 (by decide +kernel)
private theorem gf584 : test .full ⟨0,4,4,8⟩ f584 :=
  from_curve of584 poly584 (by decide +kernel)

theorem g584 : ∀ m, allowed m ⟨0,4,4,8⟩ → test m ⟨0,4,4,8⟩ (select m (Scalar.Kind.key ⟨0,4,4,8⟩))
  | .joint, _ => gj584
  | .full, _ => gf584
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p592 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002eb6657f7a41ac2e071be9230a2dfc838b9600007fffffffffffffffffffffffffffffffffffff15dd754d635cab2699d72f68fbbe15bc6ac440000080000000000000000000000000000000000259bcd893dfd694a2ec2a2f8f1d0e0c9dc4b0181c95857ffffffffffffffffffffffffffffffffd42a63917b95446e2e5f535ff5cee50fd84d45177e3b40080000000000000000000000000000000f714422748f3a163cc526f1dbd33d64e1411fb6bd840000080000000000000000000000000000263659c5734298660960f3d6c207ca170dde8dd0b65800000008000000000000000000000000000339dc9e2835fcabeeae03c09baaba0e4a48f1d447400000000007fffffffffffffffffffffffd74d28f64e2b9a61906023a567e632c5c3ff71874010000000000000⟩
private theorem poly592 : (p592).test ⟨0,4,5,0⟩ 292 = true := by decide +kernel
private def c592 : Splits := [(696,[699, 702, 709, 723, 751, 807, 919])]
private theorem oj592 : Curve.complete j592 697 p592 :=
  standalone (s := c592) (by decide +kernel)
private theorem gj592 : test .joint ⟨0,4,5,0⟩ j592 :=
  from_curve oj592 poly592 (by decide +kernel)
private theorem of592 : Curve.complete f592 697 p592 :=
  oj592
private theorem gf592 : test .full ⟨0,4,5,0⟩ f592 :=
  from_curve of592 poly592 (by decide +kernel)

theorem g592 : ∀ m, allowed m ⟨0,4,5,0⟩ → test m ⟨0,4,5,0⟩ (select m (Scalar.Kind.key ⟨0,4,5,0⟩))
  | .joint, _ => gj592
  | .full, _ => gf592
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p593 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000f3239ae3a2acee817a7d429ae0f542bd93200007fffffffffffffffffffffffffffffffffffffbb72d657a40d5643e8d4105f093f5c942396c000008000000000000000000000000000000000006479f8bce1791a8b0c962623f5af5989ec3ab2b431d780000000000000000000000000000000014849fb74a9c0c9889269bd1be37a1aff2c46c5d2a13c007ffffffffffffffffffffffffffffff96630abb223a2f2c83615623fa4abf21a06b0a923f2c0000080000000000000000000000000000ca50c303b6be38f0e2f10b143c84b8b259f4d9f03cc800000007ffffffffffffffffffffffffff57fd8ca52a6c0cf02d44687230774caf6e18509c17c00000000007ffffffffffffffffffffffff8b26207a8095a5448be44e07ddc19d1ebffd0826ab0000000000000⟩
private theorem poly593 : (p593).test ⟨0,4,5,1⟩ 292 = true := by decide +kernel
private def c593 : Splits := [(408,[643, 650, 663, 689, 741, 845, 1053])]
private theorem oj593 : Curve.complete j593 409 p593 :=
  standalone (s := c593) (by decide +kernel)
private theorem gj593 : test .joint ⟨0,4,5,1⟩ j593 :=
  from_curve oj593 poly593 (by decide +kernel)
private def cf593 : Patch := ⟨1,175,234,[]⟩
private theorem of593 : Curve.complete f593 176 p593 :=
  transfer_sound (w := cf593) oj593 (by decide +kernel)
private theorem gf593 : test .full ⟨0,4,5,1⟩ f593 :=
  from_curve of593 poly593 (by decide +kernel)

theorem g593 : ∀ m, allowed m ⟨0,4,5,1⟩ → test m ⟨0,4,5,1⟩ (select m (Scalar.Kind.key ⟨0,4,5,1⟩))
  | .joint, _ => gj593
  | .full, _ => gf593
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p594 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002c76f495e2bf2d4286d30fd70a2dfc838b9600007fffffffffffffffffffffffffffffffffffff4ed390c074f35a70db2132d13bbe15bc6ac4400000800000000000000000000000000000000000011efbd969000a9f5f5ab548a50e0c9dc4b0181c9585800000000000000000000000000000000a6f15aba441307250888538a7f7ee50fd84d45177e3b4007fffffffffffffffffffffffffffffd76e0fc4058cde0f4d782dde601ed3d64e1411fb6bd84000008000000000000000000000000000497ae3850d532bd3f48454ea2a9148a170dde8dd0b65800000007fffffffffffffffffffffffffc0cb76f40d65250f520ec6eec8721120e4a48f1d447400000000007ffffffffffffffffffffffffce12337a20c83982415799d8b426825c3ff71874010000000000000⟩
private theorem poly594 : (p594).test ⟨0,4,5,2⟩ 292 = true := by decide +kernel
private def c594 : Splits := [(447,[706, 709, 715, 728, 753, 804, 905, 1107])]
private theorem oj594 : Curve.complete j594 448 p594 :=
  standalone (s := c594) (by decide +kernel)
private theorem gj594 : test .joint ⟨0,4,5,2⟩ j594 :=
  from_curve oj594 poly594 (by decide +kernel)
private def cf594 : Patch := ⟨1,187,259,[]⟩
private theorem of594 : Curve.complete f594 192 p594 :=
  transfer_sound (w := cf594) oj594 (by decide +kernel)
private theorem gf594 : test .full ⟨0,4,5,2⟩ f594 :=
  from_curve of594 poly594 (by decide +kernel)

theorem g594 : ∀ m, allowed m ⟨0,4,5,2⟩ → test m ⟨0,4,5,2⟩ (select m (Scalar.Kind.key ⟨0,4,5,2⟩))
  | .joint, _ => gj594
  | .full, _ => gf594
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p595 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002b573c2116fdedccc6aea3310a2dfc838b9600007fffffffffffffffffffffffffffffffffffff6b4e9e79fdbeb215fbc634855bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffed4d00d7c2d94c59d98f2f825690e0c9dc4b0181c95858000000000000000000000000000000011054d64ea851e880759cd39fc456e50fd84d45177e3b4007fffffffffffffffffffffffffffffc2a98d84f4aed346424e1b96014fa3d64e1411fb6bd840000080000000000000000000000000006d06a2796862acfabe7b77c089c9aea170dde8dd0b65800000007fffffffffffffffffffffffffa117638922d607b19ba0ba4827cdc3e0e4a48f1d447400000000008000000000000000000000000fab20584bfcf8336df024999cf082d5c3ff71874010000000000000⟩
private theorem poly595 : (p595).test ⟨0,4,5,3⟩ 292 = true := by decide +kernel
private def c595 : Splits := [(541,[809, 812, 818, 829, 851, 895, 983, 1159])]
private theorem oj595 : Curve.complete j595 542 p595 :=
  standalone (s := c595) (by decide +kernel)
private theorem gj595 : test .joint ⟨0,4,5,3⟩ j595 :=
  from_curve oj595 poly595 (by decide +kernel)
private def cf595 : Patch := ⟨1,270,270,[(274,[814, 819, 830, 852, 896, 983, 1157])]⟩
private theorem of595 : Curve.complete f595 275 p595 :=
  transfer_sound (w := cf595) oj595 (by decide +kernel)
private theorem gf595 : test .full ⟨0,4,5,3⟩ f595 :=
  from_curve of595 poly595 (by decide +kernel)

theorem g595 : ∀ m, allowed m ⟨0,4,5,3⟩ → test m ⟨0,4,5,3⟩ (select m (Scalar.Kind.key ⟨0,4,5,3⟩))
  | .joint, _ => gj595
  | .full, _ => gf595
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p596 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000e1281396e698f7257836783ae0f542bd93200007fffffffffffffffffffffffffffffffffffffd7ede4112cd8ade909791213293f5c942396c000007fffffffffffffffffffffffffffffffffff382b0a5fa60dd589462e6900b9af5989ec3ab2b431d78000000000000000000000000000000007de81b4baedaedf3f63b1be7030fa1aff2c46c5d2a13c007fffffffffffffffffffffffffffffe4a1ae6ca1459829bd0c0319e0d57bf21a06b0a923f2c0000080000000000000000000000000003030cb24967b64b5d8263387a300b18b259f4d9f03cc800000007fffffffffffffffffffffffffd5cbc55f6817a3714c6639e08263278af6e18509c17c00000000008000000000000000000000000b7c5f2851f9ceef9298efdc8f8a3481ebffd0826ab0000000000000⟩
private theorem poly596 : (p596).test ⟨0,4,5,4⟩ 292 = true := by decide +kernel
private def c596 : Splits := [(68,[346, 354, 370, 401, 464]),(408,[930, 932, 937, 946, 964, 1000, 1073, 1219])]
private theorem oj596 : Curve.complete j596 409 p596 :=
  standalone (s := c596) (by decide +kernel)
private theorem gj596 : test .joint ⟨0,4,5,4⟩ j596 :=
  from_curve oj596 poly596 (by decide +kernel)
private def cf596 : Patch := ⟨44,337,70,[(385,[933, 935, 939, 948, 966, 1002, 1074, 1218])]⟩
private theorem of596 : Curve.complete f596 386 p596 :=
  transfer_sound (w := cf596) oj596 (by decide +kernel)
private theorem gf596 : test .full ⟨0,4,5,4⟩ f596 :=
  from_curve of596 poly596 (by decide +kernel)

theorem g596 : ∀ m, allowed m ⟨0,4,5,4⟩ → test m ⟨0,4,5,4⟩ (select m (Scalar.Kind.key ⟨0,4,5,4⟩))
  | .joint, _ => gj596
  | .full, _ => gf596
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
