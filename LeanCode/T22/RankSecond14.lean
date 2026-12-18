import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p454 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000d7ae7572b26392ad9692d4dae0f542bd93200007fffffffffffffffffffffffffffffffffffffe7b661570bfe53a3c5caafe1a93f5c942396c000007ffffffffffffffffffffffffffffffffffe8894ee02c2ea4506380c9ac081af5989ec3ab2b431d7800000000000000000000000000000000bed677a6e5f411de1ad4113f44ffa1aff2c46c5d2a13c007fffffffffffffffffffffffffffffd75024611ebd04540453396195b1fbf21a06b0a923f2c0000080000000000000000000000000004717166b52de8390974e659c2640bd8b259f4d9f03cc800000007fffffffffffffffffffffffffc1084d09c30e054524f8dc3825cdea0af6e18509c17c00000000008000000000000000000000001d65719e6fe7049392d96d10fa8f9041ebffd0826ab0000000000000⟩
private theorem poly454 : (p454).test ⟨0,3,4,6⟩ 292 = true := by decide +kernel
private def c454 : Splits := [(0,[547, 682, 749, 783, 800, 808])]
private theorem oj454 : Curve.complete j454 403 p454 :=
  standalone (s := c454) (by decide +kernel)
private theorem gj454 : test .joint ⟨0,3,4,6⟩ j454 :=
  from_curve oj454 poly454 (by decide +kernel)
private def cf454 : Patch := ⟨140,399,2,[(0,[618, 648, 663, 671, 675])]⟩
private theorem of454 : Curve.complete f454 544 p454 :=
  transfer_sound (w := cf454) oj454 (by decide +kernel)
private theorem gf454 : test .full ⟨0,3,4,6⟩ f454 :=
  from_curve of454 poly454 (by decide +kernel)

theorem g454 : ∀ m, allowed m ⟨0,3,4,6⟩ → test m ⟨0,3,4,6⟩ (select m (Scalar.Kind.key ⟨0,3,4,6⟩))
  | .joint, _ => gj454
  | .full, _ => gf454
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p455 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002750fd90b5b16c0acc171b430a2dfc838b9600007fffffffffffffffffffffffffffffffffffffd39e31beacc65290720511591bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffa6d6fdbab0d538a10e1be131e490e0c9dc4b0181c9585800000000000000000000000000000002a5e6e289161b16f5bd90b3d313d6e50fd84d45177e3b4007fffffffffffffffffffffffffffff712beae44b59023301cf99dc6246c3d64e1411fb6bd84000008000000000000000000000000000f8d1023653ab0bd88fe253aad1fa9ea170dde8dd0b65800000007fffffffffffffffffffffffff2364d3b25e9af271b87c8801d0c570e0e4a48f1d447400000000008000000000000000000000006afa51fbf9a582560266f22f015ccb75c3ff71874010000000000000⟩
private theorem poly455 : (p455).test ⟨0,3,4,7⟩ 292 = true := by decide +kernel
private def c455 : Splits := [(402,[1238, 1240, 1244, 1253, 1270, 1304, 1373])]
private theorem oj455 : Curve.complete j455 403 p455 :=
  standalone (s := c455) (by decide +kernel)
private theorem gj455 : test .joint ⟨0,3,4,7⟩ j455 :=
  from_curve oj455 poly455 (by decide +kernel)
private def cf455 : Patch := ⟨145,399,2,[(0,[626, 659, 675, 683, 687, 689])]⟩
private theorem of455 : Curve.complete f455 550 p455 :=
  transfer_sound (w := cf455) oj455 (by decide +kernel)
private theorem gf455 : test .full ⟨0,3,4,7⟩ f455 :=
  from_curve of455 poly455 (by decide +kernel)

theorem g455 : ∀ m, allowed m ⟨0,3,4,7⟩ → test m ⟨0,3,4,7⟩ (select m (Scalar.Kind.key ⟨0,3,4,7⟩))
  | .joint, _ => gj455
  | .full, _ => gf455
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p464 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002ef2b720e11dea388a18fe780a2dfc838b9600007fffffffffffffffffffffffffffffffffffff110f237ca949cc1993ac9a6a9bbe15bc6ac44000008000000000000000000000000000000000027eaa9c65c68c80e01d5f3752050e0c9dc4b0181c95857ffffffffffffffffffffffffffffffffcc2c7285e9fc18f1f830434f13dee50fd84d45177e3b40080000000000000000000000000000001c1476ff45a20a9d9e136230bd723d64e1411fb6bd840000080000000000000000000000000000131179216b956a7b55b3785d1c828a170dde8dd0b65800000008000000000000000000000000000c27cb455840fe63a34e0661f7f1ca0e4a48f1d447400000000007fffffffffffffffffffffffdf60c786d11ef63c46e63477f6c021b5c3ff71874010000000000000⟩
private theorem poly464 : (p464).test ⟨0,3,5,0⟩ 292 = true := by decide +kernel
private def c464 : Splits := [(692,[748, 804, 917])]
private theorem oj464 : Curve.complete j464 693 p464 :=
  standalone (s := c464) (by decide +kernel)
private theorem gj464 : test .joint ⟨0,3,5,0⟩ j464 :=
  from_curve oj464 poly464 (by decide +kernel)
private theorem of464 : Curve.complete f464 693 p464 :=
  oj464
private theorem gf464 : test .full ⟨0,3,5,0⟩ f464 :=
  from_curve of464 poly464 (by decide +kernel)

theorem g464 : ∀ m, allowed m ⟨0,3,5,0⟩ → test m ⟨0,3,5,0⟩ (select m (Scalar.Kind.key ⟨0,3,5,0⟩))
  | .joint, _ => gj464
  | .full, _ => gf464
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p465 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002dd2feac155caac2c9f491d20a2dfc838b9600007fffffffffffffffffffffffffffffffffffff2d8a3136321523beb4519c1ebbbe15bc6ac4400000800000000000000000000000000000000001525bae088b213bde56f77a2ec90e0c9dc4b0181c9585800000000000000000000000000000000358fee1a4e3afa4d6544c36458b6e50fd84d45177e3b4007fffffffffffffffffffffffffffffecfcc530e37c15e0ceb723daad07f3d64e1411fb6bd8400000800000000000000000000000000024bcd68671c8d7ce7f525a5c31008ea170dde8dd0b65800000007fffffffffffffffffffffffffe10e69496af4f28883c6d3bf7edacf60e4a48f1d447400000000007ffffffffffffffffffffffff22ac4a77b0f6ad790c0df74086e3c65c3ff71874010000000000000⟩
private theorem poly465 : (p465).test ⟨0,3,5,1⟩ 292 = true := by decide +kernel
private def c465 : Splits := []
private theorem oj465 : Curve.complete j465 417 p465 :=
  standalone (s := c465) (by decide +kernel)
private theorem gj465 : test .joint ⟨0,3,5,1⟩ j465 :=
  from_curve oj465 poly465 (by decide +kernel)
private def cf465 : Patch := ⟨1,183,234,[]⟩
private theorem of465 : Curve.complete f465 184 p465 :=
  transfer_sound (w := cf465) oj465 (by decide +kernel)
private theorem gf465 : test .full ⟨0,3,5,1⟩ f465 :=
  from_curve of465 poly465 (by decide +kernel)

theorem g465 : ∀ m, allowed m ⟨0,3,5,1⟩ → test m ⟨0,3,5,1⟩ (select m (Scalar.Kind.key ⟨0,3,5,1⟩))
  | .joint, _ => gj465
  | .full, _ => gf465
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p466 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000ee66cbd188923c4589ab70eae0f542bd93200007fffffffffffffffffffffffffffffffffffffc35714fa93a0292146fcdf46493f5c942396c000008000000000000000000000000000000000000caeea8e6fe7524985853f03d9af5989ec3ab2b431d780000000000000000000000000000000034fbcde4e6289e8d9b73167ddf2fa1aff2c46c5d2a13c007ffffffffffffffffffffffffffffff2bd6ba5f0df5907ebd9b0861a12ebf21a06b0a923f2c000008000000000000000000000000000181831d3999d72fc6dc329bb8568518b259f4d9f03cc800000007fffffffffffffffffffffffffeb1e1c9f8021f1b8ef1d97b2f4bcd60af6e18509c17c000000000080000000000000000000000001a6eb42b6fff52648de837ab35ec7b1ebffd0826ab0000000000000⟩
private theorem poly466 : (p466).test ⟨0,3,5,2⟩ 292 = true := by decide +kernel
private def c466 : Splits := [(483,[740, 742, 745, 751, 763, 787, 835, 932, 1125])]
private theorem oj466 : Curve.complete j466 484 p466 :=
  standalone (s := c466) (by decide +kernel)
private theorem gj466 : test .joint ⟨0,3,5,2⟩ j466 :=
  from_curve oj466 poly466 (by decide +kernel)
private def cf466 : Patch := ⟨1,223,259,[]⟩
private theorem of466 : Curve.complete f466 228 p466 :=
  transfer_sound (w := cf466) oj466 (by decide +kernel)
private theorem gf466 : test .full ⟨0,3,5,2⟩ f466 :=
  from_curve of466 poly466 (by decide +kernel)

theorem g466 : ∀ m, allowed m ⟨0,3,5,2⟩ → test m ⟨0,3,5,2⟩ (select m (Scalar.Kind.key ⟨0,3,5,2⟩))
  | .joint, _ => gj466
  | .full, _ => gf466
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p467 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002b938dc27dda2bd749abb8860a2dfc838b9600007fffffffffffffffffffffffffffffffffffff66804ca943abd308f59b9f86fbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffef9bdd14e144ab1daca27ffe8510e0c9dc4b0181c95858000000000000000000000000000000010856e54316b8bd043f6dc38ee266e50fd84d45177e3b4007fffffffffffffffffffffffffffffc373c0b2c1c0004eb862ff49ef6993d64e1411fb6bd840000080000000000000000000000000006bd4546f27e7da1c1340a008ef715aa170dde8dd0b65800000007fffffffffffffffffffffffffa1a6427395d6b7cd16eaba723d9234e0e4a48f1d4474000000000080000000000000000000000017bebee8cef0540e2476356c2bca71c5c3ff71874010000000000000⟩
private theorem poly467 : (p467).test ⟨0,3,5,3⟩ 292 = true := by decide +kernel
private def c467 : Splits := [(80,[349, 352, 359, 372, 399, 453]),(401,[882, 884, 889, 899, 919, 958, 1037, 1195])]
private theorem oj467 : Curve.complete j467 402 p467 :=
  standalone (s := c467) (by decide +kernel)
private theorem gj467 : test .joint ⟨0,3,5,3⟩ j467 :=
  from_curve oj467 poly467 (by decide +kernel)
private def cf467 : Patch := ⟨26,318,82,[(347,[921, 960, 1038, 1194])]⟩
private theorem of467 : Curve.complete f467 348 p467 :=
  transfer_sound (w := cf467) oj467 (by decide +kernel)
private theorem gf467 : test .full ⟨0,3,5,3⟩ f467 :=
  from_curve of467 poly467 (by decide +kernel)

theorem g467 : ∀ m, allowed m ⟨0,3,5,3⟩ → test m ⟨0,3,5,3⟩ (select m (Scalar.Kind.key ⟨0,3,5,3⟩))
  | .joint, _ => gj467
  | .full, _ => gf467
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p468 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002a73d54db218ec6189874be00a2dfc838b9600007fffffffffffffffffffffffffffffffffffff82fb5a62cc772aae1640a13b1bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffdcd6ee2f0d8df6cd903c042c5150e0c9dc4b0181c958580000000000000000000000000000000171ba60d77af79e5fac8243a4273ee50fd84d45177e3b4007fffffffffffffffffffffffffffffaeaf3e73b0e1f585ad38ed01909a63d64e1411fb6bd840000080000000000000000000000000008f60136382f75b42dd37c2df4ea9c0a170dde8dd0b65800000007fffffffffffffffffffffffff81f22f08ab479a6f607cadcb9cede7a0e4a48f1d447400000000008000000000000000000000002a88bc0978e0c8a96e50e0683d788c75c3ff71874010000000000000⟩
private theorem poly468 : (p468).test ⟨0,3,5,4⟩ 292 = true := by decide +kernel
private def c468 : Splits := [(32,[304, 305, 308, 314, 325, 348, 394, 486])]
private theorem oj468 : Curve.complete j468 392 p468 :=
  standalone (s := c468) (by decide +kernel)
private theorem gj468 : test .joint ⟨0,3,5,4⟩ j468 :=
  from_curve oj468 poly468 (by decide +kernel)
private def cf468 : Patch := ⟨95,356,34,[]⟩
private theorem of468 : Curve.complete f468 456 p468 :=
  transfer_sound (w := cf468) oj468 (by decide +kernel)
private theorem gf468 : test .full ⟨0,3,5,4⟩ f468 :=
  from_curve of468 poly468 (by decide +kernel)

theorem g468 : ∀ m, allowed m ⟨0,3,5,4⟩ → test m ⟨0,3,5,4⟩ (select m (Scalar.Kind.key ⟨0,3,5,4⟩))
  | .joint, _ => gj468
  | .full, _ => gf468
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p469 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000dc6b4484cc7e44e98764a68ae0f542bd93200007fffffffffffffffffffffffffffffffffffffdfd222b41c6b80c667a1e0fa693f5c942396c000007ffffffffffffffffffffffffffffffffffee05ffc31347c0d47bf1d81e09daf5989ec3ab2b431d78000000000000000000000000000000009e5f49794a677fe9088796932407a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffddf8e966e0014e3ee0af9e3dbb43bbf21a06b0a923f2c0000080000000000000000000000000003ba3f0c7f4acf42337ba4c91e4a0b78b259f4d9f03cc800000007fffffffffffffffffffffffffcb6a09349592d45b38af8b0c541888caf6e18509c17c00000000008000000000000000000000001470e86360f069c192b92e76c50ce261ebffd0826ab0000000000000⟩
private theorem poly469 : (p469).test ⟨0,3,5,5⟩ 292 = true := by decide +kernel
private def c469 : Splits := [(401,[1126, 1132, 1144, 1168, 1217, 1315])]
private theorem oj469 : Curve.complete j469 402 p469 :=
  standalone (s := c469) (by decide +kernel)
private theorem gj469 : test .joint ⟨0,3,5,5⟩ j469 :=
  from_curve oj469 poly469 (by decide +kernel)
private def cf469 : Patch := ⟨113,387,13,[]⟩
private theorem of469 : Curve.complete f469 506 p469 :=
  transfer_sound (w := cf469) oj469 (by decide +kernel)
private theorem gf469 : test .full ⟨0,3,5,5⟩ f469 :=
  from_curve of469 poly469 (by decide +kernel)

theorem g469 : ∀ m, allowed m ⟨0,3,5,5⟩ → test m ⟨0,3,5,5⟩ (select m (Scalar.Kind.key ⟨0,3,5,5⟩))
  | .joint, _ => gj469
  | .full, _ => gf469
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
