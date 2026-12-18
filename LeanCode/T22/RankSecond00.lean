import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p0 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x80000000000000000000000000000000000000000000000173a63097bf9a0f0310736a21c07003407fffffffffffffffffffffffffffffffffffffffffffdc87e8d99b1b84bcf066429e0093052672008000000000000000000000000000000000000000016e11f916d1c767a9e17666a263ff6f71ed40007ffffffffffffffffffffffffffffffffffffff7e0918f4895ee938ef54542e01910242e7b6800008000000000000000000000000000000000001b6432265041aa29f192b30de1862db7621b05efd29f7fffffffffffffffffffffffffffffffffc9a15d9ef9181df5b6d245b500cd1efc02da8cac0ec400800000000000000000000000000000003a13a9b9a4fb6a6afc6988eddab571f09827ec88200000007fffffffffffffffffffffffffffffe760cc0b74c4a9d56ad47a082547514e715befc3afc000000080000000000000000000000000002abd0ac10e635e3cdfdce4baab141a5e210c06995e80000000007ffffffffffffffffffffffffff344edf6c1b2a9235ed2d81b2ff39ef5e69f6ac70c000000000000⟩
private theorem poly0 : (p0).test ⟨0,0,0,0⟩ 292 = true := by decide +kernel
private def c0 : Splits := [(120,[213, 220, 234, 261, 316, 425, 534, 589, 616, 630, 637])]
private theorem oj0 : Curve.complete j0 337 p0 :=
  standalone (s := c0) (by decide +kernel)
private theorem gj0 : test .joint ⟨0,0,0,0⟩ j0 :=
  from_curve oj0 poly0 (by decide +kernel)
private theorem of0 : Curve.complete f0 337 p0 :=
  oj0
private theorem gf0 : test .full ⟨0,0,0,0⟩ f0 :=
  from_curve of0 poly0 (by decide +kernel)

theorem g0 : ∀ m, allowed m ⟨0,0,0,0⟩ → test m ⟨0,0,0,0⟩ (select m (Scalar.Kind.key ⟨0,0,0,0⟩))
  | .joint, _ => gj0
  | .full, _ => gf0
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p1 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x80000000000000000000000000000000000000000000000173a63097bf9a0f0310736a21c07003407fffffffffffffffffffffffffffffffffffffffffffdc87e8d99b1b84bcf066429e0093052672008000000000000000000000000000000000000000014a1aea7d599f78f1dce8d1e263ff6f71ed40007ffffffffffffffffffffffffffffffffffffffb6ff34679af59883309e579641910242e7b6800007ffffffffffffffffffffffffffffffffffff5da545aa8d44189b8c5bb697a062db7621b05efd29f80000000000000000000000000000000009c6854c7c195e0ac90fb45df8a7d1efc02da8cac0ec4007ffffffffffffffffffffffffffffffda18361d7893a114997273fe200cf71f09827ec882000000080000000000000000000000000000458d8aa96d6b4ceaea9b8d4d40c54114e715befc3afc00000007ffffffffffffffffffffffffffc343a9d63bc7fb286121b4fe6968a725e210c06995e8000000000800000000000000000000000024c84920bffc13c8c9a28379d65b6f4f5e69f6ac70c000000000000⟩
private theorem poly1 : (p1).test ⟨0,0,0,1⟩ 292 = true := by decide +kernel
private def c1 : Splits := [(4,[235, 238, 243, 253, 274, 315, 397, 562, 727, 809, 850, 871, 881, 886]),(88,[1098, 1222])]
private theorem oj1 : Curve.complete j1 89 p1 :=
  standalone (s := c1) (by decide +kernel)
private theorem gj1 : test .joint ⟨0,0,0,1⟩ j1 :=
  from_curve oj1 poly1 (by decide +kernel)
private def cf1 : Patch := ⟨101,83,6,[]⟩
private theorem of1 : Curve.complete f1 184 p1 :=
  transfer_sound (w := cf1) oj1 (by decide +kernel)
private theorem gf1 : test .full ⟨0,0,0,1⟩ f1 :=
  from_curve of1 poly1 (by decide +kernel)

theorem g1 : ∀ m, allowed m ⟨0,0,0,1⟩ → test m ⟨0,0,0,1⟩ (select m (Scalar.Kind.key ⟨0,0,0,1⟩))
  | .joint, _ => gj1
  | .full, _ => gf1
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p2 : Curve.Power := ⟨76871562945048024770214214014624326927356264448000000,0x8000000000000000000000000000000000000000000000007be2103295335a565ad12360957aabc07ffffffffffffffffffffffffffffffffffffffffffff42d4d9dde5e819450221634aadbac622600800000000000000000000000000000000000000000620bf3f6a07d2e13481e69b621552525f9c0007fffffffffffffffffffffffffffffffffffffffaa71a9e398417ef25f81e54d5db00c0f7e7800007ffffffffffffffffffffffffffffffffffff01ad22fab22484dd552ebec5b820f3d20b3aca5463580000000000000000000000000000000007a6519502e068bcbce616cae06b9b4feab9e2ee404ec007ffffffffffffffffffffffffffffffe585108a7247d92b810a1a79cb7a325fadd62a42d60000000800000000000000000000000000002ee1ad860bd8c512d4d89ba8aa6759b1a25c94febe5400000007ffffffffffffffffffffffffffd69e810022389579a6c1de9062b5598ca0b0402331f8000000000800000000000000000000000018c96bcb5bf454551f1d487b533d36e51f78a78ed04000000000000⟩
private theorem poly2 : (p2).test ⟨0,0,0,2⟩ 292 = true := by decide +kernel
private def c2 : Splits := [(201,[1118, 1131, 1156, 1207, 1308])]
private theorem oj2 : Curve.complete j2 202 p2 :=
  standalone (s := c2) (by decide +kernel)
private theorem gj2 : test .joint ⟨0,0,0,2⟩ j2 :=
  from_curve oj2 poly2 (by decide +kernel)
private def cf2 : Patch := ⟨132,198,2,[]⟩
private theorem of2 : Curve.complete f2 335 p2 :=
  transfer_sound (w := cf2) oj2 (by decide +kernel)
private theorem gf2 : test .full ⟨0,0,0,2⟩ f2 :=
  from_curve of2 poly2 (by decide +kernel)

theorem g2 : ∀ m, allowed m ⟨0,0,0,2⟩ → test m ⟨0,0,0,2⟩ (select m (Scalar.Kind.key ⟨0,0,0,2⟩))
  | .joint, _ => gj2
  | .full, _ => gf2
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p3 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x80000000000000000000000000000000000000000000000173a63097bf9a0f0310736a21c07003407fffffffffffffffffffffffffffffffffffffffffffdc87e8d99b1b84bcf066429e009305267200800000000000000000000000000000000000000001022ccd4a694f9b81d3cda86263ff6f71ed400080000000000000000000000000000000000000028eb6b4dbe22f717b3325e66c1910242e7b6800007fffffffffffffffffffffffffffffffffffaac698c359f97049472bcc20ab062db7621b05efd29f800000000000000000000000000000000241f643195291661a454d46349ddd1efc02da8cac0ec4007ffffffffffffffffffffffffffffff87062d21351b75f06cca2adca4d0371f09827ec882000000080000000000000000000000000000d3bc867ad9a95186127818a6bda6d914e715befc3afc00000007ffffffffffffffffffffffffff44735c2a918b85b187698263e6d77225e210c06995e800000000080000000000000000000000006ff03da367bde635f10d2f6a1d13da0f5e69f6ac70c000000000000⟩
private theorem poly3 : (p3).test ⟨0,0,0,3⟩ 292 = true := by decide +kernel
private def c3 : Splits := []
private theorem oj3 : Curve.complete j3 272 p3 :=
  standalone (s := c3) (by decide +kernel)
private theorem gj3 : test .joint ⟨0,0,0,3⟩ j3 :=
  from_curve oj3 poly3 (by decide +kernel)
private def cf3 : Patch := ⟨143,268,2,[(0,[652, 710, 739, 754, 761, 765, 767]),(415,[1184, 1185, 1188, 1193, 1203, 1223, 1263, 1344])]⟩
private theorem of3 : Curve.complete f3 416 p3 :=
  transfer_sound (w := cf3) oj3 (by decide +kernel)
private theorem gf3 : test .full ⟨0,0,0,3⟩ f3 :=
  from_curve of3 poly3 (by decide +kernel)

theorem g3 : ∀ m, allowed m ⟨0,0,0,3⟩ → test m ⟨0,0,0,3⟩ (select m (Scalar.Kind.key ⟨0,0,0,3⟩))
  | .joint, _ => gj3
  | .full, _ => gf3
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p4 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x80000000000000000000000000000000000000000000000173a63097bf9a0f0310736a21c07003407fffffffffffffffffffffffffffffffffffffffffffdc87e8d99b1b84bcf066429e009305267200800000000000000000000000000000000000000000de35beb0f127acc9cf4013a263ff6f71ed400080000000000000000000000000000000000000061e186c0cfb9a661f47c61cf01910242e7b6800007fffffffffffffffffffffffffffffffffff853cbaf7b28c07a90e5ed47c43862db7621b05efd29f800000000000000000000000000000000314bd3a421b0f28d11f76465f278d1efc02da8cac0ec4007ffffffffffffffffffffffffffffff5d7d28a3135f605e5676064be731d71f09827ec8820000000800000000000000000000000000011ad404638fc853d3a6665e537c17a514e715befc3afc00000007ffffffffffffffffffffffffff050b3554bc6d4af61a8d6916a58ed7a5e210c06995e80000000008000000000000000000000000958437e4bb9ecf6c84c2856240700f6f5e69f6ac70c000000000000⟩
private theorem poly4 : (p4).test ⟨0,0,0,4⟩ 292 = true := by decide +kernel
private def c4 : Splits := [(306,[1219, 1221, 1226, 1235, 1253, 1290, 1364])]
private theorem oj4 : Curve.complete j4 307 p4 :=
  standalone (s := c4) (by decide +kernel)
private theorem gj4 : test .joint ⟨0,0,0,4⟩ j4 :=
  from_curve oj4 poly4 (by decide +kernel)
private def cf4 : Patch := ⟨149,303,2,[(0,[655, 710, 737, 751, 758, 761, 763]),(457,[1223, 1225, 1229, 1238, 1256, 1292, 1363])]⟩
private theorem of4 : Curve.complete f4 458 p4 :=
  transfer_sound (w := cf4) oj4 (by decide +kernel)
private theorem gf4 : test .full ⟨0,0,0,4⟩ f4 :=
  from_curve of4 poly4 (by decide +kernel)

theorem g4 : ∀ m, allowed m ⟨0,0,0,4⟩ → test m ⟨0,0,0,4⟩ (select m (Scalar.Kind.key ⟨0,0,0,4⟩))
  | .joint, _ => gj4
  | .full, _ => gf4
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p16 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x800000000000000000000000000000000000000000000001b594bfa197dcc694ccc97f2a908fcff87fffffffffffffffffffffffffffffffffffffffffffd7babcecbbf664a509750009c482ef2f29008000000000000000000000000000000000000000018a135a59e8c79c9bcba440ee560cc3b3d980007ffffffffffffffffffffffffffffffffffffff7e3d0f3b3fc9c47bc64e74c731b34a6983e90000080000000000000000000000000000000000018c09fc354b70aeda77226f0b1d3201b004ea3e1c4ad7fffffffffffffffffffffffffffffffffd48c5b914975bf756d5318adfa2f75bf0d606814297a0080000000000000000000000000000000285cfde8a6989a91910137aeccb3c48f060cdb64caa000007ffffffffffffffffffffffffffffff1dd7f95160928ed7b3fe52343efa54ab5278d6a68e000000080000000000000000000000000002bcb77d366af87763a13ac9fb60975faf65bd3555c80000000007fffffffffffffffffffffffffb30a7868c2175fc3b3272bda6303c2e8f942678b56000000000000⟩
private theorem poly16 : (p16).test ⟨0,0,1,0⟩ 292 = true := by decide +kernel
private def c16 : Splits := [(0,[35]),(153,[229, 236, 250, 278, 334, 390, 418, 432, 439, 442, 444]),(520,[814, 817, 822, 832, 853, 894, 977])]
private theorem oj16 : Curve.complete j16 521 p16 :=
  standalone (s := c16) (by decide +kernel)
private theorem gj16 : test .joint ⟨0,0,1,0⟩ j16 :=
  from_curve oj16 poly16 (by decide +kernel)
private theorem of16 : Curve.complete f16 521 p16 :=
  oj16
private theorem gf16 : test .full ⟨0,0,1,0⟩ f16 :=
  from_curve of16 poly16 (by decide +kernel)

theorem g16 : ∀ m, allowed m ⟨0,0,1,0⟩ → test m ⟨0,0,1,0⟩ (select m (Scalar.Kind.key ⟨0,0,1,0⟩))
  | .joint, _ => gj16
  | .full, _ => gf16
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p17 : Curve.Power := ⟨76871562945048024770214214014624326927356264448000000,0x80000000000000000000000000000000000000000000000091dc3fe087f4423199987fb8dada9aa87ffffffffffffffffffffffffffffffffffffffffffff293944ee952218c587c555896d64fba6300800000000000000000000000000000000000000000775ec3ead03539f697b23964c75996914880007ffffffffffffffffffffffffffffffffffffffe7bbb8e4c5cad1420288280fd09118cdd6a3000007ffffffffffffffffffffffffffffffffffffbbceb528f188b6f24e1ba6ec3710ab3aac4e14b418f800000000000000000000000000000000037c670e8b0a680b96d295d9d814a7c9504757806b87e007fffffffffffffffffffffffffffffff2feee757839d15d00e94fa3650ef41850204492198e000008000000000000000000000000000017671ca0ad2a86f423e0c154fb8fecc6e3c628478cda00000007ffffffffffffffffffffffffffebc6dae275c43f3ea7970b29935d544a8fcc94671c9800000000080000000000000000000000000aec35ed4aab7510efa2983c988425da2fdc0cd2e72000000000000⟩
private theorem poly17 : (p17).test ⟨0,0,1,1⟩ 292 = true := by decide +kernel
private def c17 : Splits := [(132,[1020, 1022, 1026, 1033, 1047, 1075, 1131, 1244])]
private theorem oj17 : Curve.complete j17 133 p17 :=
  standalone (s := c17) (by decide +kernel)
private theorem gj17 : test .joint ⟨0,0,1,1⟩ j17 :=
  from_curve oj17 poly17 (by decide +kernel)
private def cf17 : Patch := ⟨100,124,9,[(0,[629, 713, 755, 776, 786])]⟩
private theorem of17 : Curve.complete f17 224 p17 :=
  transfer_sound (w := cf17) oj17 (by decide +kernel)
private theorem gf17 : test .full ⟨0,0,1,1⟩ f17 :=
  from_curve of17 poly17 (by decide +kernel)

theorem g17 : ∀ m, allowed m ⟨0,0,1,1⟩ → test m ⟨0,0,1,1⟩ (select m (Scalar.Kind.key ⟨0,0,1,1⟩))
  | .joint, _ => gj17
  | .full, _ => gf17
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p18 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x800000000000000000000000000000000000000000000001b594bfa197dcc694ccc97f2a908fcff87fffffffffffffffffffffffffffffffffffffffffffd7babcecbbf664a509750009c482ef2f290080000000000000000000000000000000000000000142253d26f877bf2bc289176e560cc3b3d980007fffffffffffffffffffffffffffffffffffffff029462162f7231048e27b97b1b34a6983e9000007fffffffffffffffffffffffffffffffffffcdace42c05dc39ad35d837a7e2d3201b004ea3e1c4ad80000000000000000000000000000000017a1a49e2da7144e321a519030d8f75bf0d606814297a007ffffffffffffffffffffffffffffffaf73c6e246f15e84ec67ca59718e7c48f060cdb64caa00000800000000000000000000000000008d4cd3cabd9e9729ff9089abb1209254ab5278d6a68e00000007ffffffffffffffffffffffffff83ec69d18c2e830089e9082f78cf625faf65bd3555c8000000000800000000000000000000000046589c0933e34869629d1eadece8a6ee8f942678b56000000000000⟩
private theorem poly18 : (p18).test ⟨0,0,1,2⟩ 292 = true := by decide +kernel
private def c18 : Splits := [(0,[582, 745, 827, 868, 888, 898, 903]),(255,[1165, 1168, 1173, 1184, 1206, 1250, 1337])]
private theorem oj18 : Curve.complete j18 256 p18 :=
  standalone (s := c18) (by decide +kernel)
private theorem gj18 : test .joint ⟨0,0,1,2⟩ j18 :=
  from_curve oj18 poly18 (by decide +kernel)
private def cf18 : Patch := ⟨132,252,2,[(0,[646, 712, 745, 762, 770, 774, 776]),(386,[1166, 1169, 1174, 1185, 1206, 1249, 1335])]⟩
private theorem of18 : Curve.complete f18 387 p18 :=
  transfer_sound (w := cf18) oj18 (by decide +kernel)
private theorem gf18 : test .full ⟨0,0,1,2⟩ f18 :=
  from_curve of18 poly18 (by decide +kernel)

theorem g18 : ∀ m, allowed m ⟨0,0,1,2⟩ → test m ⟨0,0,1,2⟩ (select m (Scalar.Kind.key ⟨0,0,1,2⟩))
  | .joint, _ => gj18
  | .full, _ => gf18
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p19 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x800000000000000000000000000000000000000000000001b594bfa197dcc694ccc97f2a908fcff87fffffffffffffffffffffffffffffffffffffffffffd7babcecbbf664a509750009c482ef2f29008000000000000000000000000000000000000000011e2e2e8d804fd073bdfb82ae560cc3b3d98000800000000000000000000000000000000000000291f6194748dd25a8a2c7efff1b34a6983e9000007fffffffffffffffffffffffffffffffffffa82306605e6ed10cfd0b40037b53201b004ea3e1c4ad80000000000000000000000000000000024ce1410ba2ef0799fbce192d973f75bf0d606814297a007ffffffffffffffffffffffffffffff85eac264253548f2d613a5c8b3f01c48f060cdb64caa0000080000000000000000000000000000d46451b373bd9977937ecf586f915e54ab5278d6a68e00000007ffffffffffffffffffffffffff448442fbb71048451d0ceee23786c7dfaf65bd3555c800000000080000000000000000000000006bec964a87c4319ff65274a61044dc4e8f942678b56000000000000⟩
private theorem poly19 : (p19).test ⟨0,0,1,3⟩ 292 = true := by decide +kernel
private def c19 : Splits := [(316,[1231, 1235, 1244, 1262, 1298, 1369])]
private theorem oj19 : Curve.complete j19 317 p19 :=
  standalone (s := c19) (by decide +kernel)
private theorem gj19 : test .joint ⟨0,0,1,3⟩ j19 :=
  from_curve oj19 poly19 (by decide +kernel)
private def cf19 : Patch := ⟨144,313,2,[]⟩
private theorem of19 : Curve.complete f19 462 p19 :=
  transfer_sound (w := cf19) oj19 (by decide +kernel)
private theorem gf19 : test .full ⟨0,0,1,3⟩ f19 :=
  from_curve of19 poly19 (by decide +kernel)

theorem g19 : ∀ m, allowed m ⟨0,0,1,3⟩ → test m ⟨0,0,1,3⟩ (select m (Scalar.Kind.key ⟨0,0,1,3⟩))
  | .joint, _ => gj19
  | .full, _ => gf19
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p20 : Curve.Power := ⟨76871562945048024770214214014624326927356264448000000,0x80000000000000000000000000000000000000000000000091dc3fe087f4423199987fb8dada9aa87ffffffffffffffffffffffffffffffffffffffffffff293944ee952218c587c555896d64fba63008000000000000000000000000000000000000000005367b551580d4b3e9324a4a4c759969148800080000000000000000000000000000000000000020b1d457d761808c43d22b78109118cdd6a3000007fffffffffffffffffffffffffffffffffffd6330d86e7ab22ceec14c2ca5bf10ab3aac4e14b418f80000000000000000000000000000000010a8d68117924437047525dc80afa7c9504757806b87e007ffffffffffffffffffffffffffffffc975e9f7567dbbcaea952b12a770941850204492198e00000800000000000000000000000000005e7e9a8963498941b7cf0701ba00b8c6e3c628478cda00000007ffffffffffffffffffffffffffac5eb40ca0a604833abaf1dc5214b9ca8fcc94671c9800000000080000000000000000000000003080302e9e8c5e478357ee34bbe05b3a2fdc0cd2e72000000000000⟩
private theorem poly20 : (p20).test ⟨0,0,1,4⟩ 292 = true := by decide +kernel
private def c20 : Splits := [(341,[1255, 1257, 1261, 1269, 1285, 1317, 1382])]
private theorem oj20 : Curve.complete j20 342 p20 :=
  standalone (s := c20) (by decide +kernel)
private theorem gj20 : test .joint ⟨0,0,1,4⟩ j20 :=
  from_curve oj20 poly20 (by decide +kernel)
private def cf20 : Patch := ⟨149,338,2,[]⟩
private theorem of20 : Curve.complete f20 493 p20 :=
  transfer_sound (w := cf20) oj20 (by decide +kernel)
private theorem gf20 : test .full ⟨0,0,1,4⟩ f20 :=
  from_curve of20 poly20 (by decide +kernel)

theorem g20 : ∀ m, allowed m ⟨0,0,1,4⟩ → test m ⟨0,0,1,4⟩ (select m (Scalar.Kind.key ⟨0,0,1,4⟩))
  | .joint, _ => gj20
  | .full, _ => gf20
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p32 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x80000000000000000000000000000000000000000000000263d106ecc6a38ac4fdbc99ae39902f987fffffffffffffffffffffffffffffffffffffffffffc822912d451297c1a8a31d659841574a9800800000000000000000000000000000000000000002159c12b4a3708f6925a7f65dc28621b10c20007ffffffffffffffffffffffffffffffffffffff5963d8c06d9aa3888138c758d825a19ddeecc00008000000000000000000000000000000000001cc1f06b56fc8cdbcfd1020b5b86d40b4774b87ad0bb7fffffffffffffffffffffffffffffffffd51f75cdb7cff0eb8798eb061b9f3c0e69d07bc49aec0080000000000000000000000000000000212e94636e82714eac897b7248a87970d35327d1d18000007ffffffffffffffffffffffffffffff575790c5045b5da2acf5276739a2227da8888b4020000000080000000000000000000000000002eb30cd78950e6f801afba833deab09ea968ddee1d00000000007fffffffffffffffffffffffff553a47580a415ccd25406bced12b941858389fc873000000000000⟩
private theorem poly32 : (p32).test ⟨0,0,2,0⟩ 292 = true := by decide +kernel
private def c32 : Splits := []
private theorem oj32 : Curve.complete j32 615 p32 :=
  standalone (s := c32) (by decide +kernel)
private theorem gj32 : test .joint ⟨0,0,2,0⟩ j32 :=
  from_curve oj32 poly32 (by decide +kernel)
private theorem of32 : Curve.complete f32 615 p32 :=
  oj32
private theorem gf32 : test .full ⟨0,0,2,0⟩ f32 :=
  from_curve of32 poly32 (by decide +kernel)

theorem g32 : ∀ m, allowed m ⟨0,0,2,0⟩ → test m ⟨0,0,2,0⟩ (select m (Scalar.Kind.key ⟨0,0,2,0⟩))
  | .joint, _ => gj32
  | .full, _ => gf32
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
