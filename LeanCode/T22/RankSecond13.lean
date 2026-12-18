import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p438 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000028ad07a6e84ee98b0f389d3e0a2dfc838b9600007fffffffffffffffffffffffffffffffffffffb254d23469e81bde4b357aa69bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffbbeac8dda2f74bb4fd95ad8046d0e0c9dc4b0181c9585800000000000000000000000000000002348575e920430a1e1a4d23aced0ee50fd84d45177e3b4007fffffffffffffffffffffffffffff86baa05129483a04830e8fd8af2fe3d64e1411fb6bd84000008000000000000000000000000000d412f537b820b7d31ab0591cd869e4a170dde8dd0b65800000007fffffffffffffffffffffffff43a7c607bc2abfeaea3494d2872e2f20e4a48f1d447400000000008000000000000000000000006043f36bd2a869956f1258057e889fb5c3ff71874010000000000000⟩
private theorem poly438 : (p438).test ⟨0,3,3,6⟩ 292 = true := by decide +kernel
private def c438 : Splits := [(406,[1266, 1270, 1278, 1294, 1325, 1387])]
private theorem oj438 : Curve.complete j438 407 p438 :=
  standalone (s := c438) (by decide +kernel)
private theorem gj438 : test .joint ⟨0,3,3,6⟩ j438 :=
  from_curve oj438 poly438 (by decide +kernel)
private def cf438 : Patch := ⟨152,403,2,[(0,[632, 670, 689])]⟩
private theorem of438 : Curve.complete f438 560 p438 :=
  transfer_sound (w := cf438) oj438 (by decide +kernel)
private theorem gf438 : test .full ⟨0,3,3,6⟩ f438 :=
  from_curve of438 poly438 (by decide +kernel)

theorem g438 : ∀ m, allowed m ⟨0,3,3,6⟩ → test m ⟨0,3,3,6⟩ (select m (Scalar.Kind.key ⟨0,3,3,6⟩))
  | .joint, _ => gj438
  | .full, _ => gf438
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p439 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000d2f1a6609848e071a5c1032ae0f542bd93200007fffffffffffffffffffffffffffffffffffffef9a9ff9fb91268123f37ec8e93f5c942396c000007ffffffffffffffffffffffffffffffffffe30c9dfd451587cc4b0fbb3a065af5989ec3ab2b431d7800000000000000000000000000000000df4da5d48180a3d32d208beb65f7a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffd0a75f5b5d78ba6927f6d48570203bf21a06b0a923f2c000008000000000000000000000000000528a3c0eb11012fdf6e27ea667e0c38b259f4d9f03cc800000007fffffffffffffffffffffffffb6a690def089362f11422d63f7834b4af6e18509c17c00000000008000000000000000000000002659fad97edd9f6592f9abab30123e21ebffd0826ab0000000000000⟩
private theorem poly439 : (p439).test ⟨0,3,3,7⟩ 292 = true := by decide +kernel
private def c439 : Splits := [(0,[573, 721, 795, 832, 850, 859, 864])]
private theorem oj439 : Curve.complete j439 405 p439 :=
  standalone (s := c439) (by decide +kernel)
private theorem gj439 : test .joint ⟨0,3,3,7⟩ j439 :=
  from_curve oj439 poly439 (by decide +kernel)
private def cf439 : Patch := ⟨155,401,2,[(0,[638, 677, 696, 706, 711, 713])]⟩
private theorem of439 : Curve.complete f439 561 p439 :=
  transfer_sound (w := cf439) oj439 (by decide +kernel)
private theorem gf439 : test .full ⟨0,3,3,7⟩ f439 :=
  from_curve of439 poly439 (by decide +kernel)

theorem g439 : ∀ m, allowed m ⟨0,3,3,7⟩ → test m ⟨0,3,3,7⟩ (select m (Scalar.Kind.key ⟨0,3,3,7⟩))
  | .joint, _ => gj439
  | .full, _ => gf439
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p448 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000fba5840c2a8b81659b20699ae0f542bd93200007fffffffffffffffffffffffffffffffffffffaec045e3fa67a4598480ac79693f5c942396c00000800000000000000000000000000000000000e132cabd39c0cf09c4dc1506f9af5989ec3ab2b431d77ffffffffffffffffffffffffffffffffec0f807e1d764f2740ab1114bb4fa1aff2c46c5d2a13c0080000000000000000000000000000000d928df407919e61aa75df253505bf21a06b0a923f2c000007fffffffffffffffffffffffffffffff98829cbf814303601fef67cff18b259f4d9f03cc8000000080000000000000000000000000007073df982c400091d4f5856716848af6e18509c17c00000000007ffffffffffffffffffffffff7d1775d1c061b5cff241718d7335ae1ebffd0826ab0000000000000⟩
private theorem poly448 : (p448).test ⟨0,3,4,0⟩ 292 = true := by decide +kernel
private def c448 : Splits := [(685,[686, 688, 692, 699, 713, 742, 799, 913])]
private theorem oj448 : Curve.complete j448 686 p448 :=
  standalone (s := c448) (by decide +kernel)
private theorem gj448 : test .joint ⟨0,3,4,0⟩ j448 :=
  from_curve oj448 poly448 (by decide +kernel)
private theorem of448 : Curve.complete f448 686 p448 :=
  oj448
private theorem gf448 : test .full ⟨0,3,4,0⟩ f448 :=
  from_curve of448 poly448 (by decide +kernel)

theorem g448 : ∀ m, allowed m ⟨0,3,4,0⟩ → test m ⟨0,3,4,0⟩ (select m (Scalar.Kind.key ⟨0,3,4,0⟩))
  | .joint, _ => gj448
  | .full, _ => gf448
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p449 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002e0f504d7c38e8cd4cf1a7270a2dfc838b9600007fffffffffffffffffffffffffffffffffffff28bbdf65780244b1ae2707205bbe15bc6ac4400000800000000000000000000000000000000001774971da71d7281b882c81f1b10e0c9dc4b0181c95858000000000000000000000000000000002d91fd0ebca1ced12f15b35376c6e50fd84d45177e3b4007fffffffffffffffffffffffffffffedc6f85eb08d42e944cc078e9b21e3d64e1411fb6bd84000008000000000000000000000000000238a887c314e04efd41782a496a83aa170dde8dd0b65800000007fffffffffffffffffffffffffe19d4833ddf5a2a3ff10d3e9949f4060e4a48f1d447400000000007ffffffffffffffffffffffffa3e6337fe02c6b24746f04697482b55c3ff71874010000000000000⟩
private theorem poly449 : (p449).test ⟨0,3,4,1⟩ 292 = true := by decide +kernel
private def c449 : Splits := []
private theorem oj449 : Curve.complete j449 430 p449 :=
  standalone (s := c449) (by decide +kernel)
private theorem gj449 : test .joint ⟨0,3,4,1⟩ j449 :=
  from_curve oj449 poly449 (by decide +kernel)
private def cf449 : Patch := ⟨1,196,234,[]⟩
private theorem of449 : Curve.complete f449 197 p449 :=
  transfer_sound (w := cf449) oj449 (by decide +kernel)
private theorem gf449 : test .full ⟨0,3,4,1⟩ f449 :=
  from_curve of449 poly449 (by decide +kernel)

theorem g449 : ∀ m, allowed m ⟨0,3,4,1⟩ → test m ⟨0,3,4,1⟩ (select m (Scalar.Kind.key ⟨0,3,4,1⟩))
  | .joint, _ => gj449
  | .full, _ => gf449
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p450 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002cef97d8b077a9578ccd3a810a2dfc838b9600007fffffffffffffffffffffffffffffffffffff4536ed1f00cd9c56cecc08d47bbe15bc6ac44000008000000000000000000000000000000000004afa837d366be319c1c4c4ce750e0c9dc4b0181c958580000000000000000000000000000000096f578a320e0b02c9c2a3368bb9ee50fd84d45177e3b4007fffffffffffffffffffffffffffffd902761f9faf382039a1f5463c52b3d64e1411fb6bd84000008000000000000000000000000000471647708c5d86169e0ea57af5e0a0a170dde8dd0b65800000007fffffffffffffffffffffffffc1e934c8f366854648a2c742f3faf320e4a48f1d447400000000008000000000000000000000000d086058a7f33b4d91219b42a8f64605c3ff71874010000000000000⟩
private theorem poly450 : (p450).test ⟨0,3,4,2⟩ 292 = true := by decide +kernel
private def c450 : Splits := [(106,[366, 371, 380, 398, 434])]
private theorem oj450 : Curve.complete j450 407 p450 :=
  standalone (s := c450) (by decide +kernel)
private theorem gj450 : test .joint ⟨0,3,4,2⟩ j450 :=
  from_curve oj450 poly450 (by decide +kernel)
private def cf450 : Patch := ⟨1,289,116,[(291,[826, 848, 892, 980, 1155])]⟩
private theorem of450 : Curve.complete f450 292 p450 :=
  transfer_sound (w := cf450) oj450 (by decide +kernel)
private theorem gf450 : test .full ⟨0,3,4,2⟩ f450 :=
  from_curve of450 poly450 (by decide +kernel)

theorem g450 : ∀ m, allowed m ⟨0,3,4,2⟩ → test m ⟨0,3,4,2⟩ (select m (Scalar.Kind.key ⟨0,3,4,2⟩))
  | .joint, _ => gj450
  | .full, _ => gf450
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p451 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000e9a9fcbf6e778a0998d99f3ae0f542bd93200007fffffffffffffffffffffffffffffffffffffcb3b539d8332fbfea525ae2d893f5c942396c000007fffffffffffffffffffffffffffffffffffb4e3dc5ffe558a07fe7457e3bdaf5989ec3ab2b431d78000000000000000000000000000000005572fc1281b53082adbf912a0027a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffec14a6a02f9b0f1d0f7d4ba9f4812bf21a06b0a923f2c000008000000000000000000000000000238b5776f7cf0269cd5742c5c708578b259f4d9f03cc800000007fffffffffffffffffffffffffe0bc6074ad9d22a2db66e8dec672374af6e18509c17c00000000008000000000000000000000000a9b747dc5f68ff848fec214e8e17591ebffd0826ab0000000000000⟩
private theorem poly451 : (p451).test ⟨0,3,4,3⟩ 292 = true := by decide +kernel
private def c451 : Splits := [(368,[1004, 1008, 1016, 1032, 1064, 1128, 1256])]
private theorem oj451 : Curve.complete j451 369 p451 :=
  standalone (s := c451) (by decide +kernel)
private theorem gj451 : test .joint ⟨0,3,4,3⟩ j451 :=
  from_curve oj451 poly451 (by decide +kernel)
private def cf451 : Patch := ⟨93,333,34,[(428,[1033, 1065, 1128, 1254])]⟩
private theorem of451 : Curve.complete f451 429 p451 :=
  transfer_sound (w := cf451) oj451 (by decide +kernel)
private theorem gf451 : test .full ⟨0,3,4,3⟩ f451 :=
  from_curve of451 poly451 (by decide +kernel)

theorem g451 : ∀ m, allowed m ⟨0,3,4,3⟩ → test m ⟨0,3,4,3⟩ (select m (Scalar.Kind.key ⟨0,3,4,3⟩))
  | .joint, _ => gj451
  | .full, _ => gf451
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p452 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002ab026ef18f52a6c0c8461350a2dfc838b9600007fffffffffffffffffffffffffffffffffffff7e2d089212644ba110160c3cbbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffdf25ca6c2bf95591634f54a87fd0e0c9dc4b0181c958580000000000000000000000000000000169bc6fcbe95e72e376533393454ee50fd84d45177e3b4007fffffffffffffffffffffffffffffaf7971a17df3228e234dd0b57eb453d64e1411fb6bd840000080000000000000000000000000008e2dc559427c886431fceb27b4516ca170dde8dd0b65800000007fffffffffffffffffffffffff82810df31e484a8adbc6adf5b2b258a0e4a48f1d44740000000000800000000000000000000000329c5a99fbd4248424d6f13acc527b65c3ff71874010000000000000⟩
private theorem poly452 : (p452).test ⟨0,3,4,4⟩ 292 = true := by decide +kernel
private def c452 : Splits := [(6,[278, 280, 284, 291, 306, 335, 393, 510])]
private theorem oj452 : Curve.complete j452 391 p452 :=
  standalone (s := c452) (by decide +kernel)
private theorem gj452 : test .joint ⟨0,3,4,4⟩ j452 :=
  from_curve oj452 poly452 (by decide +kernel)
private def cf452 : Patch := ⟨117,381,8,[(500,[1222, 1317])]⟩
private theorem of452 : Curve.complete f452 501 p452 :=
  transfer_sound (w := cf452) oj452 (by decide +kernel)
private theorem gf452 : test .full ⟨0,3,4,4⟩ f452 :=
  from_curve of452 poly452 (by decide +kernel)

theorem g452 : ∀ m, allowed m ⟨0,3,4,4⟩ → test m ⟨0,3,4,4⟩ (select m (Scalar.Kind.key ⟨0,3,4,4⟩))
  | .joint, _ => gj452
  | .full, _ => gf452
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p453 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000029906e7a4d33eaf64c5ff48f0a2dfc838b9600007fffffffffffffffffffffffffffffffffffff9aa8164b9b2fa34630bb0df0dbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffcc60db865842a14146e8d8d64c10e0c9dc4b0181c9585800000000000000000000000000000001d31feb604d9d543ee367b3a88a26e50fd84d45177e3b4007fffffffffffffffffffffffffffff9ab4ef626d1517c51823be6d1fe523d64e1411fb6bd84000008000000000000000000000000000b1b9844d9d8c098afbf40dfe1389d2a170dde8dd0b65800000007fffffffffffffffffffffffff62ccfa8833b92d2d2558a14f120e0b60e4a48f1d44740000000000800000000000000000000000456657baa5c4991f6eb19c36de009615c3ff71874010000000000000⟩
private theorem poly453 : (p453).test ⟨0,3,4,5⟩ 292 = true := by decide +kernel
private def c453 : Splits := [(398,[1206, 1226, 1267, 1348])]
private theorem oj453 : Curve.complete j453 399 p453 :=
  standalone (s := c453) (by decide +kernel)
private theorem gj453 : test .joint ⟨0,3,4,5⟩ j453 :=
  from_curve oj453 poly453 (by decide +kernel)
private def cf453 : Patch := ⟨131,395,2,[(529,[1190, 1192, 1197, 1207, 1227, 1267, 1347])]⟩
private theorem of453 : Curve.complete f453 530 p453 :=
  transfer_sound (w := cf453) oj453 (by decide +kernel)
private theorem gf453 : test .full ⟨0,3,4,5⟩ f453 :=
  from_curve of453 poly453 (by decide +kernel)

theorem g453 : ∀ m, allowed m ⟨0,3,4,5⟩ → test m ⟨0,3,4,5⟩ (select m (Scalar.Kind.key ⟨0,3,4,5⟩))
  | .joint, _ => gj453
  | .full, _ => gf453
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
