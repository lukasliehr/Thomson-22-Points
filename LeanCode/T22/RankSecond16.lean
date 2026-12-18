import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p486 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000027f812c2b3ba2f6b86415d3f0a2dfc838b9600007fffffffffffffffffffffffffffffffffffffc0bfc7a69820b9055db539a1bbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffb4fe342647b52f69845bbc0bbb50e0c9dc4b0181c95858000000000000000000000000000000024c7f490bd50e8c92bcda53df92dee50fd84d45177e3b4007fffffffffffffffffffffffffffff845c06c7c214b2eb20cfe4bce4e213d64e1411fb6bd84000008000000000000000000000000000d7a9df567991306f1c60e043a772e0a170dde8dd0b65800000007fffffffffffffffffffffffff41fb29486328af987856945445e0dc20e4a48f1d44740000000000800000000000000000000000480917ba49ce56054b80258dd1fad2e5c3ff71874010000000000000⟩
private theorem poly486 : (p486).test ⟨0,3,6,6⟩ 292 = true := by decide +kernel
private def c486 : Splits := [(13,[293, 296, 303, 317, 344, 398, 506]),(408,[1140, 1165, 1214, 1313])]
private theorem oj486 : Curve.complete j486 409 p486 :=
  standalone (s := c486) (by decide +kernel)
private theorem gj486 : test .joint ⟨0,3,6,6⟩ j486 :=
  from_curve oj486 poly486 (by decide +kernel)
private def cf486 : Patch := ⟨110,392,15,[(0,[585, 599, 606, 610])]⟩
private theorem of486 : Curve.complete f486 509 p486 :=
  transfer_sound (w := cf486) oj486 (by decide +kernel)
private theorem gf486 : test .full ⟨0,3,6,6⟩ f486 :=
  from_curve of486 poly486 (by decide +kernel)

theorem g486 : ∀ m, allowed m ⟨0,3,6,6⟩ → test m ⟨0,3,6,6⟩ (select m (Scalar.Kind.key ⟨0,3,6,6⟩))
  | .joint, _ => gj486
  | .full, _ => gf486
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p487 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000cf2c8c4a2a84ffc975efaddae0f542bd93200007ffffffffffffffffffffffffffffffffffffff468f1cab5a4058e2a1e13c7493f5c942396c000007ffffffffffffffffffffffffffffffffffe0bdc1c026aa290877fc6abdd7daf5989ec3ab2b431d7800000000000000000000000000000000e74b96e01319cf4f634f9bfc47e7a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffcfdd2c2d90678d60b1e1f0d182064bf21a06b0a923f2c00000800000000000000000000000000053bc8a18f18ae5dca21d565e0239178b259f4d9f03cc800000007fffffffffffffffffffffffffb617b1f47d88861395f82d39e1beda4af6e18509c17c00000000008000000000000000000000001e465c48fbea438adc739ad8a1384f31ebffd0826ab0000000000000⟩
private theorem poly487 : (p487).test ⟨0,3,6,7⟩ 292 = true := by decide +kernel
private def c487 : Splits := [(2,[519, 638, 698, 728, 743])]
private theorem oj487 : Curve.complete j487 406 p487 :=
  standalone (s := c487) (by decide +kernel)
private theorem gj487 : test .joint ⟨0,3,6,7⟩ j487 :=
  from_curve oj487 poly487 (by decide +kernel)
private def cf487 : Patch := ⟨121,400,4,[(0,[599, 619, 629, 634, 636, 637, 638]),(526,[1166, 1169, 1174, 1185, 1206, 1249, 1335])]⟩
private theorem of487 : Curve.complete f487 527 p487 :=
  transfer_sound (w := cf487) oj487 (by decide +kernel)
private theorem gf487 : test .full ⟨0,3,6,7⟩ f487 :=
  from_curve of487 poly487 (by decide +kernel)

theorem g487 : ∀ m, allowed m ⟨0,3,6,7⟩ → test m ⟨0,3,6,7⟩ (select m (Scalar.Kind.key ⟨0,3,6,7⟩))
  | .joint, _ => gj487
  | .full, _ => gf487
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p576 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002ef2b720e11dea388a18fe780a2dfc838b9600007fffffffffffffffffffffffffffffffffffff110f237ca949cc1993ac9a6a9bbe15bc6ac44000008000000000000000000000000000000000027eaa9c65c68c80e01d5f3752050e0c9dc4b0181c95857ffffffffffffffffffffffffffffffffcc2c7285e9fc18f1f830434f13dee50fd84d45177e3b40080000000000000000000000000000001c1476ff45a20a9d9e136230bd723d64e1411fb6bd840000080000000000000000000000000000131179216b956a7b55b3785d1c828a170dde8dd0b65800000008000000000000000000000000000c27cb455840fe63a34e0661f7f1ca0e4a48f1d447400000000007fffffffffffffffffffffffdf60c786d11ef63c46e63477f6c021b5c3ff71874010000000000000⟩
private theorem poly576 : (p576).test ⟨0,4,4,0⟩ 292 = true := by decide +kernel
private def c576 : Splits := [(692,[748, 804, 917])]
private theorem oj576 : Curve.complete j576 693 p576 :=
  standalone (s := c576) (by decide +kernel)
private theorem gj576 : test .joint ⟨0,4,4,0⟩ j576 :=
  from_curve oj576 poly576 (by decide +kernel)
private theorem of576 : Curve.complete f576 693 p576 :=
  oj576
private theorem gf576 : test .full ⟨0,4,4,0⟩ f576 :=
  from_curve of576 poly576 (by decide +kernel)

theorem g576 : ∀ m, allowed m ⟨0,4,4,0⟩ → test m ⟨0,4,4,0⟩ (select m (Scalar.Kind.key ⟨0,4,4,0⟩))
  | .joint, _ => gj576
  | .full, _ => gf576
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p577 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002dd2feac155caac2c9f491d20a2dfc838b9600007fffffffffffffffffffffffffffffffffffff2d8a3136321523beb4519c1ebbbe15bc6ac4400000800000000000000000000000000000000001525bae088b213bde56f77a2ec90e0c9dc4b0181c9585800000000000000000000000000000000358fee1a4e3afa4d6544c36458b6e50fd84d45177e3b4007fffffffffffffffffffffffffffffecfcc530e37c15e0ceb723daad07f3d64e1411fb6bd8400000800000000000000000000000000024bcd68671c8d7ce7f525a5c31008ea170dde8dd0b65800000007fffffffffffffffffffffffffe10e69496af4f28883c6d3bf7edacf60e4a48f1d447400000000007ffffffffffffffffffffffff22ac4a77b0f6ad790c0df74086e3c65c3ff71874010000000000000⟩
private theorem poly577 : (p577).test ⟨0,4,4,1⟩ 292 = true := by decide +kernel
private def c577 : Splits := []
private theorem oj577 : Curve.complete j577 417 p577 :=
  standalone (s := c577) (by decide +kernel)
private theorem gj577 : test .joint ⟨0,4,4,1⟩ j577 :=
  from_curve oj577 poly577 (by decide +kernel)
private def cf577 : Patch := ⟨1,183,234,[]⟩
private theorem of577 : Curve.complete f577 184 p577 :=
  transfer_sound (w := cf577) oj577 (by decide +kernel)
private theorem gf577 : test .full ⟨0,4,4,1⟩ f577 :=
  from_curve of577 poly577 (by decide +kernel)

theorem g577 : ∀ m, allowed m ⟨0,4,4,1⟩ → test m ⟨0,4,4,1⟩ (select m (Scalar.Kind.key ⟨0,4,4,1⟩))
  | .joint, _ => gj577
  | .full, _ => gf577
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p578 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000ee66cbd188923c4589ab70eae0f542bd93200007fffffffffffffffffffffffffffffffffffffc35714fa93a0292146fcdf46493f5c942396c000008000000000000000000000000000000000000caeea8e6fe7524985853f03d9af5989ec3ab2b431d780000000000000000000000000000000034fbcde4e6289e8d9b73167ddf2fa1aff2c46c5d2a13c007ffffffffffffffffffffffffffffff2bd6ba5f0df5907ebd9b0861a12ebf21a06b0a923f2c000008000000000000000000000000000181831d3999d72fc6dc329bb8568518b259f4d9f03cc800000007fffffffffffffffffffffffffeb1e1c9f8021f1b8ef1d97b2f4bcd60af6e18509c17c000000000080000000000000000000000001a6eb42b6fff52648de837ab35ec7b1ebffd0826ab0000000000000⟩
private theorem poly578 : (p578).test ⟨0,4,4,2⟩ 292 = true := by decide +kernel
private def c578 : Splits := [(483,[740, 742, 745, 751, 763, 787, 835, 932, 1125])]
private theorem oj578 : Curve.complete j578 484 p578 :=
  standalone (s := c578) (by decide +kernel)
private theorem gj578 : test .joint ⟨0,4,4,2⟩ j578 :=
  from_curve oj578 poly578 (by decide +kernel)
private def cf578 : Patch := ⟨1,223,259,[]⟩
private theorem of578 : Curve.complete f578 228 p578 :=
  transfer_sound (w := cf578) oj578 (by decide +kernel)
private theorem gf578 : test .full ⟨0,4,4,2⟩ f578 :=
  from_curve of578 poly578 (by decide +kernel)

theorem g578 : ∀ m, allowed m ⟨0,4,4,2⟩ → test m ⟨0,4,4,2⟩ (select m (Scalar.Kind.key ⟨0,4,4,2⟩))
  | .joint, _ => gj578
  | .full, _ => gf578
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p579 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002b938dc27dda2bd749abb8860a2dfc838b9600007fffffffffffffffffffffffffffffffffffff66804ca943abd308f59b9f86fbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffef9bdd14e144ab1daca27ffe8510e0c9dc4b0181c95858000000000000000000000000000000010856e54316b8bd043f6dc38ee266e50fd84d45177e3b4007fffffffffffffffffffffffffffffc373c0b2c1c0004eb862ff49ef6993d64e1411fb6bd840000080000000000000000000000000006bd4546f27e7da1c1340a008ef715aa170dde8dd0b65800000007fffffffffffffffffffffffffa1a6427395d6b7cd16eaba723d9234e0e4a48f1d4474000000000080000000000000000000000017bebee8cef0540e2476356c2bca71c5c3ff71874010000000000000⟩
private theorem poly579 : (p579).test ⟨0,4,4,3⟩ 292 = true := by decide +kernel
private def c579 : Splits := [(80,[349, 352, 359, 372, 399, 453]),(401,[882, 884, 889, 899, 919, 958, 1037, 1195])]
private theorem oj579 : Curve.complete j579 402 p579 :=
  standalone (s := c579) (by decide +kernel)
private theorem gj579 : test .joint ⟨0,4,4,3⟩ j579 :=
  from_curve oj579 poly579 (by decide +kernel)
private def cf579 : Patch := ⟨26,318,82,[(347,[921, 960, 1038, 1194])]⟩
private theorem of579 : Curve.complete f579 348 p579 :=
  transfer_sound (w := cf579) oj579 (by decide +kernel)
private theorem gf579 : test .full ⟨0,4,4,3⟩ f579 :=
  from_curve of579 poly579 (by decide +kernel)

theorem g579 : ∀ m, allowed m ⟨0,4,4,3⟩ → test m ⟨0,4,4,3⟩ (select m (Scalar.Kind.key ⟨0,4,4,3⟩))
  | .joint, _ => gj579
  | .full, _ => gf579
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p580 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002a73d54db218ec6189874be00a2dfc838b9600007fffffffffffffffffffffffffffffffffffff82fb5a62cc772aae1640a13b1bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffdcd6ee2f0d8df6cd903c042c5150e0c9dc4b0181c958580000000000000000000000000000000171ba60d77af79e5fac8243a4273ee50fd84d45177e3b4007fffffffffffffffffffffffffffffaeaf3e73b0e1f585ad38ed01909a63d64e1411fb6bd840000080000000000000000000000000008f60136382f75b42dd37c2df4ea9c0a170dde8dd0b65800000007fffffffffffffffffffffffff81f22f08ab479a6f607cadcb9cede7a0e4a48f1d447400000000008000000000000000000000002a88bc0978e0c8a96e50e0683d788c75c3ff71874010000000000000⟩
private theorem poly580 : (p580).test ⟨0,4,4,4⟩ 292 = true := by decide +kernel
private def c580 : Splits := [(32,[304, 305, 308, 314, 325, 348, 394, 486])]
private theorem oj580 : Curve.complete j580 392 p580 :=
  standalone (s := c580) (by decide +kernel)
private theorem gj580 : test .joint ⟨0,4,4,4⟩ j580 :=
  from_curve oj580 poly580 (by decide +kernel)
private def cf580 : Patch := ⟨95,356,34,[]⟩
private theorem of580 : Curve.complete f580 456 p580 :=
  transfer_sound (w := cf580) oj580 (by decide +kernel)
private theorem gf580 : test .full ⟨0,4,4,4⟩ f580 :=
  from_curve of580 poly580 (by decide +kernel)

theorem g580 : ∀ m, allowed m ⟨0,4,4,4⟩ → test m ⟨0,4,4,4⟩ (select m (Scalar.Kind.key ⟨0,4,4,4⟩))
  | .joint, _ => gj580
  | .full, _ => gf580
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p581 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000dc6b4484cc7e44e98764a68ae0f542bd93200007fffffffffffffffffffffffffffffffffffffdfd222b41c6b80c667a1e0fa693f5c942396c000007ffffffffffffffffffffffffffffffffffee05ffc31347c0d47bf1d81e09daf5989ec3ab2b431d78000000000000000000000000000000009e5f49794a677fe9088796932407a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffddf8e966e0014e3ee0af9e3dbb43bbf21a06b0a923f2c0000080000000000000000000000000003ba3f0c7f4acf42337ba4c91e4a0b78b259f4d9f03cc800000007fffffffffffffffffffffffffcb6a09349592d45b38af8b0c541888caf6e18509c17c00000000008000000000000000000000001470e86360f069c192b92e76c50ce261ebffd0826ab0000000000000⟩
private theorem poly581 : (p581).test ⟨0,4,4,5⟩ 292 = true := by decide +kernel
private def c581 : Splits := [(401,[1126, 1132, 1144, 1168, 1217, 1315])]
private theorem oj581 : Curve.complete j581 402 p581 :=
  standalone (s := c581) (by decide +kernel)
private theorem gj581 : test .joint ⟨0,4,4,5⟩ j581 :=
  from_curve oj581 poly581 (by decide +kernel)
private def cf581 : Patch := ⟨113,387,13,[]⟩
private theorem of581 : Curve.complete f581 506 p581 :=
  transfer_sound (w := cf581) oj581 (by decide +kernel)
private theorem gf581 : test .full ⟨0,4,4,5⟩ f581 :=
  from_curve of581 poly581 (by decide +kernel)

theorem g581 : ∀ m, allowed m ⟨0,4,4,5⟩ → test m ⟨0,4,4,5⟩ (select m (Scalar.Kind.key ⟨0,4,4,5⟩))
  | .joint, _ => gj581
  | .full, _ => gf581
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
