import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p356 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000ebb3795ded2f1067014040934cd98c8c33b80007fffffffffffffffffffffffffffffffffffffe8a009348036cd18aec36651bcc6cd8e35757000007ffffffffffffffffffffffffffffffffffe5e5e92c6b9e14c9c7b472330496980e341459f64ad6b800000000000000000000000000000000c9e2f0c398839d8998a8ebd7c18bb54ae18ba0ceaff31007fffffffffffffffffffffffffffffd62d5c63a0c234ddd4f1201d0956ce48f2b3682669b6700000800000000000000000000000000048a1e9703afeebbd0a0b5212cacb9107eb734fe9ceb5400000007fffffffffffffffffffffffffc09bb5e0f2785cfe7a4c443d7bce53d419df7cc415a6000000000080000000000000000000000012ba35f95b86425a3b0f25f175e50c3d9f83b76c2de8000000000000⟩
private theorem poly356 : (p356).test ⟨0,2,6,4⟩ 292 = true := by decide +kernel
private def c356 : Splits := [(56,[331, 336, 346, 365, 403, 479]),(412,[1002, 1018, 1051, 1117, 1248])]
private theorem oj356 : Curve.complete j356 413 p356 :=
  standalone (s := c356) (by decide +kernel)
private theorem gj356 : test .joint ⟨0,2,6,4⟩ j356 :=
  from_curve oj356 poly356 (by decide +kernel)
private def cf356 : Patch := ⟨81,353,58,[]⟩
private theorem of356 : Curve.complete f356 440 p356 :=
  transfer_sound (w := cf356) oj356 (by decide +kernel)
private theorem gf356 : test .full ⟨0,2,6,4⟩ f356 :=
  from_curve of356 poly356 (by decide +kernel)

theorem g356 : ∀ m, allowed m ⟨0,2,6,4⟩ → test m ⟨0,2,6,4⟩ (select m (Scalar.Kind.key ⟨0,2,6,4⟩))
  | .joint, _ => gj356
  | .full, _ => gf356
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p357 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000e2b5b5b78f2514b9001cdb634cd98c8c33b80007ffffffffffffffffffffffffffffffffffffff6dd9011449c78eb3f15e72bccc6cd8e35757000007ffffffffffffffffffffffffffffffffffdc8371b981c2baa1b9813449eab6980e341459f64ad6b800000000000000000000000000000000fe94ae8dcaa30e374f332be263f7b54ae18ba0ceaff31007fffffffffffffffffffffffffffffcbcb1b4418532f794f5c16f8d9ef3648f2b3682669b670000080000000000000000000000000005a67c8ea6886ac506f06e37dfa67c407eb734fe9ceb5400000007fffffffffffffffffffffffffb0c1ac2b7d30ce4f9f153dea2b7c2d3419df7cc415a600000000008000000000000000000000001c1f3489b07e7ca7dffc7b6f7ebc19959f83b76c2de8000000000000⟩
private theorem poly357 : (p357).test ⟨0,2,6,5⟩ 292 = true := by decide +kernel
private def c357 : Splits := [(26,[502, 603, 654, 679, 692, 698, 701, 703])]
private theorem oj357 : Curve.complete j357 409 p357 :=
  standalone (s := c357) (by decide +kernel)
private theorem gj357 : test .joint ⟨0,2,6,5⟩ j357 :=
  from_curve oj357 poly357 (by decide +kernel)
private def cf357 : Patch := ⟨101,379,28,[(0,[579, 592, 599, 602]),(485,[1093, 1096, 1103, 1116, 1142, 1194, 1298])]⟩
private theorem of357 : Curve.complete f357 486 p357 :=
  transfer_sound (w := cf357) oj357 (by decide +kernel)
private theorem gf357 : test .full ⟨0,2,6,5⟩ f357 :=
  from_curve of357 poly357 (by decide +kernel)

theorem g357 : ∀ m, allowed m ⟨0,2,6,5⟩ → test m ⟨0,2,6,5⟩ (select m (Scalar.Kind.key ⟨0,2,6,5⟩))
  | .joint, _ => gj357
  | .full, _ => gf357
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p358 : Curve.Power := ⟨307486251780192099080856856058497307709425057792000000,0x8000000000000000000000000000000000000000000000064ae3d8b455ba698241d14764713e2ae07fffffffffffffffffffffffffffffffffffffffffff68b8df456d2c47583e3b4031e51bd7ef1400800000000000000000000000000000000000000004892a605bb090858ffa87cbbc448842ebbe80008000000000000000000000000000000000000001b3b24f58560c3f4522cd57499799da11d1d000007fffffffffffffffffffffffffffffffffff10afe1787f7cad33919fccaf0478804bc06c8a76e479800000000000000000000000000000000666ccec7feeb7fa1ac94794f02213c6e4b2e8aef8ffbb007fffffffffffffffffffffffffffffeb22f361854c0e06eded049c38d7df6da63bcd62233cd000008000000000000000000000000000240f3821875a244bf15626f86356a7ad4e7bc54def91c00000007fffffffffffffffffffffffffe04d362757f86a8aebf4bd32490e02315df52996b1e200000000008000000000000000000000000c81665e01d23cfc81a345a48286624f352be7ceb9f8000000000000⟩
private theorem poly358 : (p358).test ⟨0,2,6,6⟩ 292 = true := by decide +kernel
private def c358 : Splits := [(8,[299, 314, 343, 401, 517])]
private theorem oj358 : Curve.complete j358 405 p358 :=
  standalone (s := c358) (by decide +kernel)
private theorem gj358 : test .joint ⟨0,2,6,6⟩ j358 :=
  from_curve oj358 poly358 (by decide +kernel)
private def cf358 : Patch := ⟨115,393,10,[(513,[1150, 1151, 1154, 1160, 1171, 1193, 1238, 1327])]⟩
private theorem of358 : Curve.complete f358 514 p358 :=
  transfer_sound (w := cf358) oj358 (by decide +kernel)
private theorem gf358 : test .full ⟨0,2,6,6⟩ f358 :=
  from_curve of358 poly358 (by decide +kernel)

theorem g358 : ∀ m, allowed m ⟨0,2,6,6⟩ → test m ⟨0,2,6,6⟩ (select m (Scalar.Kind.key ⟨0,2,6,6⟩))
  | .joint, _ => gj358
  | .full, _ => gf358
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p432 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002f6b5a63aed6664d901329220a2dfc838b9600007fffffffffffffffffffffffffffffffffffff07727fdb35240dff8757706ddbbe15bc6ac4400000800000000000000000000000000000000002c886240993f8595a7fc946d7d50e0c9dc4b0181c95857ffffffffffffffffffffffffffffffffbc30906ec6c9c1f98bd2232d4ffee50fd84d45177e3b4008000000000000000000000000000000355adcb8e7c7abac60afd8ae80b03d64e1411fb6bd84000007ffffffffffffffffffffffffffffecc7b7d95c3b0ea5ee588169d1780a170dde8dd0b65800000008000000000000000000000000001e03a893b85701d30c8e0ba4b07fea0e4a48f1d447400000000007fffffffffffffffffffffffef8804a7d705adf1b3f2561d1473ff95c3ff71874010000000000000⟩
private theorem poly432 : (p432).test ⟨0,3,3,0⟩ 292 = true := by decide +kernel
private def c432 : Splits := [(463,[677, 681, 688, 703, 732, 791, 908])]
private theorem oj432 : Curve.complete j432 464 p432 :=
  standalone (s := c432) (by decide +kernel)
private theorem gj432 : test .joint ⟨0,3,3,0⟩ j432 :=
  from_curve oj432 poly432 (by decide +kernel)
private theorem of432 : Curve.complete f432 464 p432 :=
  oj432
private theorem gf432 : test .full ⟨0,3,3,0⟩ f432 :=
  from_curve of432 poly432 (by decide +kernel)

theorem g432 : ∀ m, allowed m ⟨0,3,3,0⟩ → test m ⟨0,3,3,0⟩ (select m (Scalar.Kind.key ⟨0,3,3,0⟩))
  | .joint, _ => gj432
  | .full, _ => gf432
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p433 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000f6e8b4fa1070cf29aa4e97eae0f542bd93200007fffffffffffffffffffffffffffffffffffffb6a48486e9fa7736e2a97b60a93f5c942396c000008000000000000000000000000000000000008967bc8ec82f06c83dcb2de6ddaf5989ec3ab2b431d78000000000000000000000000000000000c86aeabb902e11c52f78bc0dc47a1aff2c46c5d2a13c007ffffffffffffffffffffffffffffffa3063d97f34cffb3e4af9162dbe9bf21a06b0a923f2c0000080000000000000000000000000000b72be25faf110b062f438f9a96ff78b259f4d9f03cc800000007ffffffffffffffffffffffffff60eb7b4c5a770ea7e1e46b138cbe5caf6e18509c17c000000000080000000000000000000000000c600982afcb62eff4455b30cb608c1ebffd0826ab0000000000000⟩
private theorem poly433 : (p433).test ⟨0,3,3,1⟩ 292 = true := by decide +kernel
private def c433 : Splits := [(456,[688, 691, 697, 709, 734, 783, 881, 1077])]
private theorem oj433 : Curve.complete j433 457 p433 :=
  standalone (s := c433) (by decide +kernel)
private theorem gj433 : test .joint ⟨0,3,3,1⟩ j433 :=
  from_curve oj433 poly433 (by decide +kernel)
private def cf433 : Patch := ⟨1,223,234,[]⟩
private theorem of433 : Curve.complete f433 224 p433 :=
  transfer_sound (w := cf433) oj433 (by decide +kernel)
private theorem gf433 : test .full ⟨0,3,3,1⟩ f433 :=
  from_curve of433 poly433 (by decide +kernel)

theorem g433 : ∀ m, allowed m ⟨0,3,3,1⟩ → test m ⟨0,3,3,1⟩ (select m (Scalar.Kind.key ⟨0,3,3,1⟩))
  | .joint, _ => gj433
  | .full, _ => gf433
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p434 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002d2be97a1753e7620fca4fd60a2dfc838b9600007fffffffffffffffffffffffffffffffffffff40689b4e46babd49c8a173d61bbe15bc6ac44000008000000000000000000000000000000000006fe8474f1d21cf56f2f9cc915d0e0c9dc4b0181c95858000000000000000000000000000000008ef787978f4784b065fb2357d9aee50fd84d45177e3b4007fffffffffffffffffffffffffffffd9cca94d6cc06528afb6d8fa2a6ca3d64e1411fb6bd8400000800000000000000000000000000045e3f9664be2b337f2d3cdc35b884ca170dde8dd0b65800000007fffffffffffffffffffffffffc27813b366673561c3ecc76d09bf6420e4a48f1d44740000000000800000000000000000000000151bfee92ae6972847a7ac1537d034f5c3ff71874010000000000000⟩
private theorem poly434 : (p434).test ⟨0,3,3,2⟩ 292 = true := by decide +kernel
private def c434 : Splits := [(310,[948, 956, 973, 1007, 1075, 1210])]
private theorem oj434 : Curve.complete j434 341 p434 :=
  standalone (s := c434) (by decide +kernel)
private theorem gj434 : test .joint ⟨0,3,3,2⟩ j434 :=
  from_curve oj434 poly434 (by decide +kernel)
private def cf434 : Patch := ⟨90,301,33,[(0,[544, 559, 566, 570, 572])]⟩
private theorem of434 : Curve.complete f434 393 p434 :=
  transfer_sound (w := cf434) oj434 (by decide +kernel)
private theorem gf434 : test .full ⟨0,3,3,2⟩ f434 :=
  from_curve of434 poly434 (by decide +kernel)

theorem g434 : ∀ m, allowed m ⟨0,3,3,2⟩ → test m ⟨0,3,3,2⟩ (select m (Scalar.Kind.key ⟨0,3,3,2⟩))
  | .joint, _ => gj434
  | .full, _ => gf434
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p435 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002c0c31054b92a7ec4fa5e3300a2dfc838b9600007fffffffffffffffffffffffffffffffffffff5ce3a907cf8614eee946758a3bbe15bc6ac44000007fffffffffffffffffffffffffffffffffff439958f1e1b68a552c920f6e210e0c9dc4b0181c9585800000000000000000000000000000000f85b032bf386660bd30fa36d1e86e50fd84d45177e3b4007fffffffffffffffffffffffffffffc508270e5be25a5fa48cc6b1cb9d73d64e1411fb6bd84000008000000000000000000000000000696fb85aa6f2345ebccaf099bac0b2a170dde8dd0b65800000007fffffffffffffffffffffffffa2c400487bd818040d7ebac6691b16e0e4a48f1d4474000000000080000000000000000000000027e5fc09d4d70bc391825711497e4fa5c3ff71874010000000000000⟩
private theorem poly435 : (p435).test ⟨0,3,3,3⟩ 292 = true := by decide +kernel
private def c435 : Splits := [(0,[517, 642, 705, 736, 752, 760, 764, 766]),(365,[1219, 1307, 1394, 1438, 1460, 1471])]
private theorem oj435 : Curve.complete j435 395 p435 :=
  standalone (s := c435) (by decide +kernel)
private theorem gj435 : test .joint ⟨0,3,3,3⟩ j435 :=
  from_curve oj435 poly435 (by decide +kernel)
private def cf435 : Patch := ⟨125,386,2,[(0,[590, 617, 631, 638, 641, 643, 644])]⟩
private theorem of435 : Curve.complete f435 513 p435 :=
  transfer_sound (w := cf435) oj435 (by decide +kernel)
private theorem gf435 : test .full ⟨0,3,3,3⟩ f435 :=
  from_curve of435 poly435 (by decide +kernel)

theorem g435 : ∀ m, allowed m ⟨0,3,3,3⟩ → test m ⟨0,3,3,3⟩ (select m (Scalar.Kind.key ⟨0,3,3,3⟩))
  | .joint, _ => gj435
  | .full, _ => gf435
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p436 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000e4ed2dad545cd7cda807cd8ae0f542bd93200007fffffffffffffffffffffffffffffffffffffd31f924072c5cedc034e7d14c93f5c942396c000007fffffffffffffffffffffffffffffffffff5d18ce318cc3c1c6776370c3a1af5989ec3ab2b431d780000000000000000000000000000000075ea2a401d41c277c00c0bd6211fa1aff2c46c5d2a13c007fffffffffffffffffffffffffffffe56be19a6e56c5323320e6cdceef6bf21a06b0a923f2c0000080000000000000000000000000002efe7d1a560091d72ceb5bd008a85d8b259f4d9f03cc800000007fffffffffffffffffffffffffd65aa449db18538cc7b03a0a9827988af6e18509c17c0000000000800000000000000000000000138ffdb8d4ed2aca491f00af1e642371ebffd0826ab0000000000000⟩
private theorem poly436 : (p436).test ⟨0,3,3,4⟩ 292 = true := by decide +kernel
private def c436 : Splits := [(398,[1357, 1428, 1464, 1482, 1491, 1495])]
private theorem oj436 : Curve.complete j436 410 p436 :=
  standalone (s := c436) (by decide +kernel)
private theorem gj436 : test .joint ⟨0,3,3,4⟩ j436 :=
  from_curve oj436 poly436 (by decide +kernel)
private def cf436 : Patch := ⟨141,401,2,[]⟩
private theorem of436 : Curve.complete f436 544 p436 :=
  transfer_sound (w := cf436) oj436 (by decide +kernel)
private theorem gf436 : test .full ⟨0,3,3,4⟩ f436 :=
  from_curve of436 poly436 (by decide +kernel)

theorem g436 : ∀ m, allowed m ⟨0,3,3,4⟩ → test m ⟨0,3,3,4⟩ (select m (Scalar.Kind.key ⟨0,3,3,4⟩))
  | .joint, _ => gj436
  | .full, _ => gf436
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p437 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000029ccc01bb4102900cf5d09e40a2dfc838b9600007fffffffffffffffffffffffffffffffffffff95d9c47ae11cc4392a9078f27bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffceafb7c376ae000519fc29527a90e0c9dc4b0181c9585800000000000000000000000000000001cb21fa54bc0428c2ad38a397a836e50fd84d45177e3b4007fffffffffffffffffffffffffffff9b7f22903a2644cd8e38a2210dff13d64e1411fb6bd84000008000000000000000000000000000b08736435d1136ac50b9364679317ea170dde8dd0b65800000007fffffffffffffffffffffffff635bd972a6b9dd48a0a2a17927d27c60e4a48f1d447400000000008000000000000000000000004d79f64b28b7f4fa2537ad096cda8505c3ff71874010000000000000⟩
private theorem poly437 : (p437).test ⟨0,3,3,5⟩ 292 = true := by decide +kernel
private def c437 : Splits := []
private theorem oj437 : Curve.complete j437 407 p437 :=
  standalone (s := c437) (by decide +kernel)
private theorem gj437 : test .joint ⟨0,3,3,5⟩ j437 :=
  from_curve oj437 poly437 (by decide +kernel)
private def cf437 : Patch := ⟨148,403,2,[(0,[624, 660, 678, 687, 692])]⟩
private theorem of437 : Curve.complete f437 554 p437 :=
  transfer_sound (w := cf437) oj437 (by decide +kernel)
private theorem gf437 : test .full ⟨0,3,3,5⟩ f437 :=
  from_curve of437 poly437 (by decide +kernel)

theorem g437 : ∀ m, allowed m ⟨0,3,3,5⟩ → test m ⟨0,3,3,5⟩ (select m (Scalar.Kind.key ⟨0,3,3,5⟩))
  | .joint, _ => gj437
  | .full, _ => gf437
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
