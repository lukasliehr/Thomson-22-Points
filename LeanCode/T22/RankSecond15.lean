import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p470 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf00008000000000000000000000000000000000000000283464641a966d76093e72940a2dfc838b9600007fffffffffffffffffffffffffffffffffffffbbf175d5de0dd9f8578aa4a35bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffb74d106366208e2d576f0c87e9d0e0c9dc4b0181c9585800000000000000000000000000000002448158004375611686ab43ceb0eee50fd84d45177e3b4007fffffffffffffffffffffffffffff852639f58f25dff396e4c870d2fc03d64e1411fb6bd84000008000000000000000000000000000d677914c39165d907126088c0d1a8ca170dde8dd0b65800000007fffffffffffffffffffffffff428a0832d6295fb3f3a0947e5ba54d20e4a48f1d44740000000000800000000000000000000000501cb64accc1b1e00206366060d4c1d5c3ff71874010000000000000⟩
private theorem poly470 : (p470).test ⟨0,3,5,6⟩ 292 = true := by decide +kernel
private def c470 : Splits := [(400,[1172, 1175, 1180, 1191, 1212, 1255, 1340])]
private theorem oj470 : Curve.complete j470 401 p470 :=
  standalone (s := c470) (by decide +kernel)
private theorem gj470 : test .joint ⟨0,3,5,6⟩ j470 :=
  from_curve oj470 poly470 (by decide +kernel)
private def cf470 : Patch := ⟨126,397,2,[(528,[1215, 1257, 1340])]⟩
private theorem of470 : Curve.complete f470 529 p470 :=
  transfer_sound (w := cf470) oj470 (by decide +kernel)
private theorem gf470 : test .full ⟨0,3,5,6⟩ f470 :=
  from_curve of470 poly470 (by decide +kernel)

theorem g470 : ∀ m, allowed m ⟨0,3,5,6⟩ → test m ⟨0,3,5,6⟩ (select m (Scalar.Kind.key ⟨0,3,5,6⟩))
  | .joint, _ => gj470
  | .full, _ => gf470
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p471 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002714abef4ed52e00491a05ee0a2dfc838b9600007fffffffffffffffffffffffffffffffffffffd86c838f66d9319d782fa6577bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffa488217d9269d9dd3b0890b5b610e0c9dc4b0181c9585800000000000000000000000000000002ade4d394a7b44271f3bfc3e3f5c6e50fd84d45177e3b4007fffffffffffffffffffffffffffff7061b7b67e47d52a8bbab628742cd3d64e1411fb6bd84000008000000000000000000000000000fa0350409425deb73b1d2b626c52f2a170dde8dd0b65800000007fffffffffffffffffffffffff22d5f4c7eb9a42563d3287d7bb00ffe0e4a48f1d4474000000000080000000000000000000000062e6b36b76b2267b4be0e15c7282dc85c3ff71874010000000000000⟩
private theorem poly471 : (p471).test ⟨0,3,5,7⟩ 292 = true := by decide +kernel
private def c471 : Splits := [(0,[538, 668, 733, 765, 781])]
private theorem oj471 : Curve.complete j471 404 p471 :=
  standalone (s := c471) (by decide +kernel)
private theorem gj471 : test .joint ⟨0,3,5,7⟩ j471 :=
  from_curve oj471 poly471 (by decide +kernel)
private def cf471 : Patch := ⟨134,400,2,[(0,[613, 639, 652])]⟩
private theorem of471 : Curve.complete f471 540 p471 :=
  transfer_sound (w := cf471) oj471 (by decide +kernel)
private theorem gf471 : test .full ⟨0,3,5,7⟩ f471 :=
  from_curve of471 poly471 (by decide +kernel)

theorem g471 : ∀ m, allowed m ⟨0,3,5,7⟩ → test m ⟨0,3,5,7⟩ (select m (Scalar.Kind.key ⟨0,3,5,7⟩))
  | .joint, _ => gj471
  | .full, _ => gf471
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p480 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002eb6657f7a41ac2e071be9230a2dfc838b9600007fffffffffffffffffffffffffffffffffffff15dd754d635cab2699d72f68fbbe15bc6ac440000080000000000000000000000000000000000259bcd893dfd694a2ec2a2f8f1d0e0c9dc4b0181c95857ffffffffffffffffffffffffffffffffd42a63917b95446e2e5f535ff5cee50fd84d45177e3b40080000000000000000000000000000000f714422748f3a163cc526f1dbd33d64e1411fb6bd840000080000000000000000000000000000263659c5734298660960f3d6c207ca170dde8dd0b65800000008000000000000000000000000000339dc9e2835fcabeeae03c09baaba0e4a48f1d447400000000007fffffffffffffffffffffffd74d28f64e2b9a61906023a567e632c5c3ff71874010000000000000⟩
private theorem poly480 : (p480).test ⟨0,3,6,0⟩ 292 = true := by decide +kernel
private def c480 : Splits := [(696,[699, 702, 709, 723, 751, 807, 919])]
private theorem oj480 : Curve.complete j480 697 p480 :=
  standalone (s := c480) (by decide +kernel)
private theorem gj480 : test .joint ⟨0,3,6,0⟩ j480 :=
  from_curve oj480 poly480 (by decide +kernel)
private theorem of480 : Curve.complete f480 697 p480 :=
  oj480
private theorem gf480 : test .full ⟨0,3,6,0⟩ f480 :=
  from_curve of480 poly480 (by decide +kernel)

theorem g480 : ∀ m, allowed m ⟨0,3,6,0⟩ → test m ⟨0,3,6,0⟩ (select m (Scalar.Kind.key ⟨0,3,6,0⟩))
  | .joint, _ => gj480
  | .full, _ => gf480
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p481 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000f3239ae3a2acee817a7d429ae0f542bd93200007fffffffffffffffffffffffffffffffffffffbb72d657a40d5643e8d4105f093f5c942396c000008000000000000000000000000000000000006479f8bce1791a8b0c962623f5af5989ec3ab2b431d780000000000000000000000000000000014849fb74a9c0c9889269bd1be37a1aff2c46c5d2a13c007ffffffffffffffffffffffffffffff96630abb223a2f2c83615623fa4abf21a06b0a923f2c0000080000000000000000000000000000ca50c303b6be38f0e2f10b143c84b8b259f4d9f03cc800000007ffffffffffffffffffffffffff57fd8ca52a6c0cf02d44687230774caf6e18509c17c00000000007ffffffffffffffffffffffff8b26207a8095a5448be44e07ddc19d1ebffd0826ab0000000000000⟩
private theorem poly481 : (p481).test ⟨0,3,6,1⟩ 292 = true := by decide +kernel
private def c481 : Splits := [(408,[643, 650, 663, 689, 741, 845, 1053])]
private theorem oj481 : Curve.complete j481 409 p481 :=
  standalone (s := c481) (by decide +kernel)
private theorem gj481 : test .joint ⟨0,3,6,1⟩ j481 :=
  from_curve oj481 poly481 (by decide +kernel)
private def cf481 : Patch := ⟨1,175,234,[]⟩
private theorem of481 : Curve.complete f481 176 p481 :=
  transfer_sound (w := cf481) oj481 (by decide +kernel)
private theorem gf481 : test .full ⟨0,3,6,1⟩ f481 :=
  from_curve of481 poly481 (by decide +kernel)

theorem g481 : ∀ m, allowed m ⟨0,3,6,1⟩ → test m ⟨0,3,6,1⟩ (select m (Scalar.Kind.key ⟨0,3,6,1⟩))
  | .joint, _ => gj481
  | .full, _ => gf481
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p482 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002c76f495e2bf2d4286d30fd70a2dfc838b9600007fffffffffffffffffffffffffffffffffffff4ed390c074f35a70db2132d13bbe15bc6ac4400000800000000000000000000000000000000000011efbd969000a9f5f5ab548a50e0c9dc4b0181c9585800000000000000000000000000000000a6f15aba441307250888538a7f7ee50fd84d45177e3b4007fffffffffffffffffffffffffffffd76e0fc4058cde0f4d782dde601ed3d64e1411fb6bd84000008000000000000000000000000000497ae3850d532bd3f48454ea2a9148a170dde8dd0b65800000007fffffffffffffffffffffffffc0cb76f40d65250f520ec6eec8721120e4a48f1d447400000000007ffffffffffffffffffffffffce12337a20c83982415799d8b426825c3ff71874010000000000000⟩
private theorem poly482 : (p482).test ⟨0,3,6,2⟩ 292 = true := by decide +kernel
private def c482 : Splits := [(447,[706, 709, 715, 728, 753, 804, 905, 1107])]
private theorem oj482 : Curve.complete j482 448 p482 :=
  standalone (s := c482) (by decide +kernel)
private theorem gj482 : test .joint ⟨0,3,6,2⟩ j482 :=
  from_curve oj482 poly482 (by decide +kernel)
private def cf482 : Patch := ⟨1,187,259,[]⟩
private theorem of482 : Curve.complete f482 192 p482 :=
  transfer_sound (w := cf482) oj482 (by decide +kernel)
private theorem gf482 : test .full ⟨0,3,6,2⟩ f482 :=
  from_curve of482 poly482 (by decide +kernel)

theorem g482 : ∀ m, allowed m ⟨0,3,6,2⟩ → test m ⟨0,3,6,2⟩ (select m (Scalar.Kind.key ⟨0,3,6,2⟩))
  | .joint, _ => gj482
  | .full, _ => gf482
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p483 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002b573c2116fdedccc6aea3310a2dfc838b9600007fffffffffffffffffffffffffffffffffffff6b4e9e79fdbeb215fbc634855bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffed4d00d7c2d94c59d98f2f825690e0c9dc4b0181c95858000000000000000000000000000000011054d64ea851e880759cd39fc456e50fd84d45177e3b4007fffffffffffffffffffffffffffffc2a98d84f4aed346424e1b96014fa3d64e1411fb6bd840000080000000000000000000000000006d06a2796862acfabe7b77c089c9aea170dde8dd0b65800000007fffffffffffffffffffffffffa117638922d607b19ba0ba4827cdc3e0e4a48f1d447400000000008000000000000000000000000fab20584bfcf8336df024999cf082d5c3ff71874010000000000000⟩
private theorem poly483 : (p483).test ⟨0,3,6,3⟩ 292 = true := by decide +kernel
private def c483 : Splits := [(541,[809, 812, 818, 829, 851, 895, 983, 1159])]
private theorem oj483 : Curve.complete j483 542 p483 :=
  standalone (s := c483) (by decide +kernel)
private theorem gj483 : test .joint ⟨0,3,6,3⟩ j483 :=
  from_curve oj483 poly483 (by decide +kernel)
private def cf483 : Patch := ⟨1,270,270,[(274,[814, 819, 830, 852, 896, 983, 1157])]⟩
private theorem of483 : Curve.complete f483 275 p483 :=
  transfer_sound (w := cf483) oj483 (by decide +kernel)
private theorem gf483 : test .full ⟨0,3,6,3⟩ f483 :=
  from_curve of483 poly483 (by decide +kernel)

theorem g483 : ∀ m, allowed m ⟨0,3,6,3⟩ → test m ⟨0,3,6,3⟩ (select m (Scalar.Kind.key ⟨0,3,6,3⟩))
  | .joint, _ => gj483
  | .full, _ => gf483
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p484 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000e1281396e698f7257836783ae0f542bd93200007fffffffffffffffffffffffffffffffffffffd7ede4112cd8ade909791213293f5c942396c000007fffffffffffffffffffffffffffffffffff382b0a5fa60dd589462e6900b9af5989ec3ab2b431d78000000000000000000000000000000007de81b4baedaedf3f63b1be7030fa1aff2c46c5d2a13c007fffffffffffffffffffffffffffffe4a1ae6ca1459829bd0c0319e0d57bf21a06b0a923f2c0000080000000000000000000000000003030cb24967b64b5d8263387a300b18b259f4d9f03cc800000007fffffffffffffffffffffffffd5cbc55f6817a3714c6639e08263278af6e18509c17c00000000008000000000000000000000000b7c5f2851f9ceef9298efdc8f8a3481ebffd0826ab0000000000000⟩
private theorem poly484 : (p484).test ⟨0,3,6,4⟩ 292 = true := by decide +kernel
private def c484 : Splits := [(68,[346, 354, 370, 401, 464]),(408,[930, 932, 937, 946, 964, 1000, 1073, 1219])]
private theorem oj484 : Curve.complete j484 409 p484 :=
  standalone (s := c484) (by decide +kernel)
private theorem gj484 : test .joint ⟨0,3,6,4⟩ j484 :=
  from_curve oj484 poly484 (by decide +kernel)
private def cf484 : Patch := ⟨44,337,70,[(385,[933, 935, 939, 948, 966, 1002, 1074, 1218])]⟩
private theorem of484 : Curve.complete f484 386 p484 :=
  transfer_sound (w := cf484) oj484 (by decide +kernel)
private theorem gf484 : test .full ⟨0,3,6,4⟩ f484 :=
  from_curve of484 poly484 (by decide +kernel)

theorem g484 : ∀ m, allowed m ⟨0,3,6,4⟩ → test m ⟨0,3,6,4⟩ (select m (Scalar.Kind.key ⟨0,3,6,4⟩))
  | .joint, _ => gj484
  | .full, _ => gf484
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p485 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002917cb377f7b6ee14665c9e50a2dfc838b9600007fffffffffffffffffffffffffffffffffffffa444b9ed0f5561603d1037ed9bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffc7c3230c1b6be3b9a0c237ddef10e0c9dc4b0181c9585800000000000000000000000000000001e31bcd7770cfab374fc5d3ca4e06e50fd84d45177e3b4007fffffffffffffffffffffffffffff99208906d2f2bdb42bf9f70543b143d64e1411fb6bd84000008000000000000000000000000000b41e20621e81af485269bd6d483a7aa170dde8dd0b65800000007fffffffffffffffffffffffff61af3cb34db7ccf62ec4a0fae6852960e4a48f1d44740000000000800000000000000000000000353f1a999fdde16a01a57a91c04cb835c3ff71874010000000000000⟩
private theorem poly485 : (p485).test ⟨0,3,6,5⟩ 292 = true := by decide +kernel
private def c485 : Splits := [(33,[489, 580, 625, 648, 659, 665, 668])]
private theorem oj485 : Curve.complete j485 406 p485 :=
  standalone (s := c485) (by decide +kernel)
private theorem gj485 : test .joint ⟨0,3,6,5⟩ j485 :=
  from_curve oj485 poly485 (by decide +kernel)
private def cf485 : Patch := ⟨96,369,35,[(470,[1053, 1060, 1074, 1103, 1161, 1276])]⟩
private theorem of485 : Curve.complete f485 471 p485 :=
  transfer_sound (w := cf485) oj485 (by decide +kernel)
private theorem gf485 : test .full ⟨0,3,6,5⟩ f485 :=
  from_curve of485 poly485 (by decide +kernel)

theorem g485 : ∀ m, allowed m ⟨0,3,6,5⟩ → test m ⟨0,3,6,5⟩ (select m (Scalar.Kind.key ⟨0,3,6,5⟩))
  | .joint, _ => gj485
  | .full, _ => gf485
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
