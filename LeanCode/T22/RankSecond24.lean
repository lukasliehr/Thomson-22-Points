import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p1314 : Curve.Power := ⟨64763612907491805140942112995648850628176784917845322987882040786944000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000310f41ef766f8629c37caa4838d3296a81e59880000000000000000007fffffffffffffffffff7d6130916fbd9ae6063cdca2698e5b433b132eb2c00000000000000000008000000000000000094d9a37622754c854493eb2d38f2bd725b26dcacfe41948535d10dc37475a9f7fffffffffffffa1e0b68781f21fc1120453753efd444e55bb43890ed2d623e98b24d2f3022eb5208000000000023abd49e4975ba56793375a3f9888646404be501264588ae2d490dab354c1966c00007ffffffff7e570fb5e0616a567c7127a8ee775831383f86de6bc39adeb21864ed625d121b80000008000001059ee257076e33d11ed5b185de97776d3f216ca5a5fc6af2478acd57343141880000000007ffff1deb242a59993005e70988d4dfca739e8edd896dfc09249d8b0656ba740a290000000000000⟩
private theorem poly1314 : (p1314).test ⟨1,2,2,2⟩ 292 = true := by decide +kernel
private def c1314 : Splits := [(0,[1464, 1513, 1537, 1549, 1555]),(118,[1715, 1733, 1742])]
private theorem oj1314 : Curve.complete j1314 206 p1314 :=
  standalone (s := c1314) (by decide +kernel)
private theorem gj1314 : test .joint ⟨1,2,2,2⟩ j1314 :=
  from_curve oj1314 poly1314 (by decide +kernel)
private def cf1314 : Patch := ⟨53,204,2,[]⟩
private theorem of1314 : Curve.complete f1314 257 p1314 :=
  transfer_sound (w := cf1314) oj1314 (by decide +kernel)
private theorem gf1314 : test .full ⟨1,2,2,2⟩ f1314 :=
  from_curve of1314 poly1314 (by decide +kernel)
private def cw1314 : Splits := []
private theorem ow1314 : Curve.complete w1314 1 p1314 :=
  standalone (s := cw1314) (by decide +kernel)
private theorem gw1314 : test .weak ⟨1,2,2,2⟩ w1314 :=
  from_curve ow1314 poly1314 (by decide +kernel)

theorem g1314 : ∀ m, allowed m ⟨1,2,2,2⟩ → test m ⟨1,2,2,2⟩ (select m (Scalar.Kind.key ⟨1,2,2,2⟩))
  | .joint, _ => gj1314
  | .full, _ => gf1314
  | .strong, _ => gf1314
  | .weak, _ => gw1314

private def p1330 : Curve.Power := ⟨3626762322819541087892758327756335635177899955399338087321394284068864000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000009994ab9b16a406060c9ba4762ec5663954ac46800000000000000000007fffffffffffffffffe64850e666adefc217c9b614beea1e897e1b9fb461000000000000000000008000000000000001d7abe87af8d8ceaacd3594edfc87df5c3f2b53ba4af3bc26efd85a32fcb95f637fffffffffffed4246bae7a87086215b0ae8b5801cbeb855c2c2c676f4bcaff4d8f54fba782e99008000000000722eec33c53b857dc7a58df2783da2761871d3a84dafab43f94a9207c16b00dbf000007ffffffe5f4c61417992cc35213c6eae7aa2cce35e7aa0144b686f495b73cb412826b9b7400000008000034b6ad0b11a1c5db55feb89cdcba563aca8ba2a4f934675ad3649891b28e5117600000000007ffd259fc8f099ff42a37dcc0c816e903f13d0e3c53a418812f078d8d3f46bfdf878000000000000⟩
private theorem poly1330 : (p1330).test ⟨1,2,3,2⟩ 292 = true := by decide +kernel
private def c1330 : Splits := []
private theorem oj1330 : Curve.complete j1330 105 p1330 :=
  standalone (s := c1330) (by decide +kernel)
private theorem gj1330 : test .joint ⟨1,2,3,2⟩ j1330 :=
  from_curve oj1330 poly1330 (by decide +kernel)
private def cf1330 : Patch := ⟨18,82,23,[]⟩
private theorem of1330 : Curve.complete f1330 100 p1330 :=
  transfer_sound (w := cf1330) oj1330 (by decide +kernel)
private theorem gf1330 : test .full ⟨1,2,3,2⟩ f1330 :=
  from_curve of1330 poly1330 (by decide +kernel)
private def cw1330 : Patch := ⟨0,20,0,[]⟩
private theorem ow1330 : Curve.complete w1330 37 p1330 :=
  transfer_sound (w := cw1330) oj1330 (by decide +kernel)
private theorem gw1330 : test .weak ⟨1,2,3,2⟩ w1330 :=
  from_curve ow1330 poly1330 (by decide +kernel)

theorem g1330 : ∀ m, allowed m ⟨1,2,3,2⟩ → test m ⟨1,2,3,2⟩ (select m (Scalar.Kind.key ⟨1,2,3,2⟩))
  | .joint, _ => gj1330
  | .full, _ => gf1330
  | .strong, _ => gf1330
  | .weak, _ => gw1330

private def p1346 : Curve.Power := ⟨1208920774273180362630919442585445211725966651799779362440464761356288000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000002d26a57aaf95e77df9aba6fa878d3e7f4b91a7c00000000000000000007ffffffffffffffffff8611fb9a9a37735f4bcb3f7523f085ec26e59bb380000000000000000000080000000000000008ce0537304d8efff7d65050eb72a7819cd0a801f1a193eb7a5481e10fee875217ffffffffffffa5bcaf9bd3d54b1876350f65b5dc821f19d68974be8a3143aa6f2fc6fe8d2ba3300800000000022a218601e610d3a7ef1bb0e3ab4ec972375f5fa36947e9ca86e30ad407900495000007fffffff80b20695338364cbc8d087481096ce41b359ed0c85bdefbdee7bee6b0d623de7c00000008000010364215f5d1b43652d971342fb710a45b2f712836b6f1edb6f6dd85e62f705d200000000007fff1e08142a8e0a1c30609d5e76712b2bcd6779cfaca21a6943e5aaf1517954a828000000000000⟩
private theorem poly1346 : (p1346).test ⟨1,2,4,2⟩ 292 = true := by decide +kernel
private def c1346 : Splits := []
private theorem oj1346 : Curve.complete j1346 3 p1346 :=
  standalone (s := c1346) (by decide +kernel)
private theorem gj1346 : test .joint ⟨1,2,4,2⟩ j1346 :=
  from_curve oj1346 poly1346 (by decide +kernel)
private def cf1346 : Splits := []
private theorem of1346 : Curve.complete f1346 1 p1346 :=
  standalone (s := cf1346) (by decide +kernel)
private theorem gf1346 : test .full ⟨1,2,4,2⟩ f1346 :=
  from_curve of1346 poly1346 (by decide +kernel)
private def cw1346 : Patch := ⟨0,1,0,[(107,[1483, 1492])]⟩
private theorem ow1346 : Curve.complete w1346 108 p1346 :=
  transfer_sound (w := cw1346) oj1346 (by decide +kernel)
private theorem gw1346 : test .weak ⟨1,2,4,2⟩ w1346 :=
  from_curve ow1346 poly1346 (by decide +kernel)

theorem g1346 : ∀ m, allowed m ⟨1,2,4,2⟩ → test m ⟨1,2,4,2⟩ (select m (Scalar.Kind.key ⟨1,2,4,2⟩))
  | .joint, _ => gj1346
  | .full, _ => gf1346
  | .strong, _ => gf1346
  | .weak, _ => gw1346

private def p1362 : Curve.Power := ⟨3626762322819541087892758327756335635177899955399338087321394284068864000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000007553354506df66edcd6a4568fe8a10c270bda8000000000000000000007fffffffffffffffffebfe6d739326db81a4a281b72e9013af107a7aaeef00000000000000000000800000000000000175960c37243cd1522328896a4e76f13e8f13ad0051a3bc26efd85a32fcb95f637ffffffffffff0e47b1f87c78ba30af8dadd6eb2940cf15ab0c900fcddbcaff4d8f54fba782e990080000000005d9da60cf10ac9e13204d462e7ffe914bc51f034f9cb4c67f94a9207c16b00dbf000007ffffffea4dfc63dbb81909193a6bd01e8e608a6d5a0ee36d70b2f2a3b73cb412826b9b740000000800002c8edf78b148736a9b19ee9c41900d9f5891044c4f15443776649891b28e5117600000000007ffd8e90b00eba3d667ec5e42a453872c7bc9bf718d18b1664a6e928d3f46bfdf878000000000000⟩
private theorem poly1362 : (p1362).test ⟨1,2,5,2⟩ 292 = true := by decide +kernel
private def c1362 : Splits := []
private theorem oj1362 : Curve.complete j1362 1 p1362 :=
  standalone (s := c1362) (by decide +kernel)
private theorem gj1362 : test .joint ⟨1,2,5,2⟩ j1362 :=
  from_curve oj1362 poly1362 (by decide +kernel)
private def cf1362 : Splits := []
private theorem of1362 : Curve.complete f1362 1 p1362 :=
  standalone (s := cf1362) (by decide +kernel)
private theorem gf1362 : test .full ⟨1,2,5,2⟩ f1362 :=
  from_curve of1362 poly1362 (by decide +kernel)
private def cw1362 : Splits := [(109,[1480, 1484, 1493])]
private theorem ow1362 : Curve.complete w1362 110 p1362 :=
  standalone (s := cw1362) (by decide +kernel)
private theorem gw1362 : test .weak ⟨1,2,5,2⟩ w1362 :=
  from_curve ow1362 poly1362 (by decide +kernel)

theorem g1362 : ∀ m, allowed m ⟨1,2,5,2⟩ → test m ⟨1,2,5,2⟩ (select m (Scalar.Kind.key ⟨1,2,5,2⟩))
  | .joint, _ => gj1362
  | .full, _ => gf1362
  | .strong, _ => gf1362
  | .weak, _ => gw1362

private def p1378 : Curve.Power := ⟨3626762322819541087892758327756335635177899955399338087321394284068864000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000063327a19fefd1761add195e2666c6606fec658c00000000000000000007fffffffffffffffffeed97bba296351616b0ee78866630e41d9a9e82c36000000000000000000008000000000000001448b1e1539eed2a5ce2203a8776e7a2fb707d9a354fbbc26efd85a32fcb95f637ffffffffffff2b59551d7d719317fc7c2d7cb4bcfb40ddd27cc1e3fd23caff4d8f54fba782e99008000000000535502f986f26c12e734779b1fe10c640e41fe7b4fd91cf9f94a9207c16b00dbf000007ffffffec7a978bbdc78f2bfccdbe42ba007a688913415481cdc8f1aab73cb412826b9b74000000080000287af8af811bca323da7899bf3fae9519f93b51ffa05b2a5c7e49891b28e5117600000000007ffdc309239dca5c786c69f039271d640c110180c29d2fdd8d822150d3f46bfdf878000000000000⟩
private theorem poly1378 : (p1378).test ⟨1,2,6,2⟩ 292 = true := by decide +kernel
private def c1378 : Splits := []
private theorem oj1378 : Curve.complete j1378 1 p1378 :=
  standalone (s := c1378) (by decide +kernel)
private theorem gj1378 : test .joint ⟨1,2,6,2⟩ j1378 :=
  from_curve oj1378 poly1378 (by decide +kernel)
private def cf1378 : Splits := []
private theorem of1378 : Curve.complete f1378 1 p1378 :=
  standalone (s := cf1378) (by decide +kernel)
private theorem gf1378 : test .full ⟨1,2,6,2⟩ f1378 :=
  from_curve of1378 poly1378 (by decide +kernel)
private def cw1378 : Splits := [(110,[1485, 1494])]
private theorem ow1378 : Curve.complete w1378 111 p1378 :=
  standalone (s := cw1378) (by decide +kernel)
private theorem gw1378 : test .weak ⟨1,2,6,2⟩ w1378 :=
  from_curve ow1378 poly1378 (by decide +kernel)

theorem g1378 : ∀ m, allowed m ⟨1,2,6,2⟩ → test m ⟨1,2,6,2⟩ (select m (Scalar.Kind.key ⟨1,2,6,2⟩))
  | .joint, _ => gj1378
  | .full, _ => gf1378
  | .strong, _ => gf1378
  | .weak, _ => gw1378

private def p1458 : Curve.Power := ⟨7253524645639082175785516655512671270355799910798676174642788568137728000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000010ee7e0e01d836cf3da05e9df2d4f76fbc569ee800000000000000000007fffffffffffffffffd246be59f9d4cb43bc6c37cbed7a32388e961a63500000000000000000000080000000000000034cbc28cef3da5da4645d6c8e6aff2dade9d09e6fa1f00f2ff5ebc2baefbfdd0d7fffffffffffde36cb1cf5c4a95d7499f6055371e1ef5b028a038e8f50f659b08908bf60953ad4008000000000cf08e0188d15680cb139df4abe01272df7a0a7df7a176926a565288df61d06924000007ffffffd08d018badc8695fdc71f5e10d7b15be75f57204165e99d4b50c54825109247e180000000800006065310933626356e8c39d48d87bd0d083d8603b21854d7056a012c46c6fff69400000000007ffac51125b42b27cb9a9f90290c5a20abb482897a7755e3b87162bc832a9d1d3a50000000000000⟩
private theorem poly1458 : (p1458).test ⟨1,3,3,2⟩ 292 = true := by decide +kernel
private def c1458 : Splits := [(37,[1417, 1430, 1457, 1510, 1617])]
private theorem oj1458 : Curve.complete j1458 47 p1458 :=
  standalone (s := c1458) (by decide +kernel)
private theorem gj1458 : test .joint ⟨1,3,3,2⟩ j1458 :=
  from_curve oj1458 poly1458 (by decide +kernel)
private def cf1458 : Patch := ⟨7,8,39,[]⟩
private theorem of1458 : Curve.complete f1458 15 p1458 :=
  transfer_sound (w := cf1458) oj1458 (by decide +kernel)
private theorem gf1458 : test .full ⟨1,3,3,2⟩ f1458 :=
  from_curve of1458 poly1458 (by decide +kernel)
private def cw1458 : Patch := ⟨0,36,0,[(100,[1469, 1472, 1478, 1489])]⟩
private theorem ow1458 : Curve.complete w1458 101 p1458 :=
  transfer_sound (w := cw1458) oj1458 (by decide +kernel)
private theorem gw1458 : test .weak ⟨1,3,3,2⟩ w1458 :=
  from_curve ow1458 poly1458 (by decide +kernel)

theorem g1458 : ∀ m, allowed m ⟨1,3,3,2⟩ → test m ⟨1,3,3,2⟩ (select m (Scalar.Kind.key ⟨1,3,3,2⟩))
  | .joint, _ => gj1458
  | .full, _ => gf1458
  | .strong, _ => gf1458
  | .weak, _ => gw1458

private def p1474 : Curve.Power := ⟨2417841548546360725261838885170890423451933303599558724880929522712576000000,0x800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000004e3778d8af3f99f3de46d8f0a9b16081a07e70000000000000000000007ffffffffffffffffff2a99e4d0cc492566dc1abcf74600d1f6051a71f4a000000000000000000008000000000000000f8e21983b514cac3e8c575ae3efa1530133da7e738355a6551f940e8fa9549af7ffffffffffff5f2ffd5dca1417e1f67eca8aee1731486ad2803430713521de58302ea7587139c0080000000003e27ddfb3da18ed009330c93b9ebcf4433d596ceb76658c38c770d84a75f0230c000007fffffff1a2129e7b4d1c8c8bdd88ecc175187e39cd47a2150841f0ebaec6d61b030c2a080000000800001d69cbd246585af7649f9bc2bf1b2d6705f495f627ccb8c453355b96cecfffcdc00000000007ffe64ab599b6e774fd1f7e2c245615666c9c4899a04dfd0ae0d4659810e345f1370000000000000⟩
private theorem poly1474 : (p1474).test ⟨1,3,4,2⟩ 292 = true := by decide +kernel
private def c1474 : Splits := []
private theorem oj1474 : Curve.complete j1474 17 p1474 :=
  standalone (s := c1474) (by decide +kernel)
private theorem gj1474 : test .joint ⟨1,3,4,2⟩ j1474 :=
  from_curve oj1474 poly1474 (by decide +kernel)
private def cf1474 : Splits := []
private theorem of1474 : Curve.complete f1474 1 p1474 :=
  standalone (s := cf1474) (by decide +kernel)
private theorem gf1474 : test .full ⟨1,3,4,2⟩ f1474 :=
  from_curve of1474 poly1474 (by decide +kernel)
private def cw1474 : Patch := ⟨0,15,0,[]⟩
private theorem ow1474 : Curve.complete w1474 107 p1474 :=
  transfer_sound (w := cw1474) oj1474 (by decide +kernel)
private theorem gw1474 : test .weak ⟨1,3,4,2⟩ w1474 :=
  from_curve ow1474 poly1474 (by decide +kernel)

theorem g1474 : ∀ m, allowed m ⟨1,3,4,2⟩ → test m ⟨1,3,4,2⟩ (select m (Scalar.Kind.key ⟨1,3,4,2⟩))
  | .joint, _ => gj1474
  | .full, _ => gf1474
  | .strong, _ => gf1474
  | .weak, _ => gw1474

private def p1490 : Curve.Power := ⟨7253524645639082175785516655512671270355799910798676174642788568137728000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000c664f433fdfa2ec35ba32bc4ccd8cc0dfd8cb1800000000000000000007fffffffffffffffffddb2f77452c6a2c2d61dcf10ccc61c83b353d0586c000000000000000000008000000000000002889070474aa262f3104355870edd517289a150fbaf500f2ff5ebc2baefbfdd0d7fffffffffffe57b33e63602df9747d595eec5d6d08bcd0c6610039b22f659b08908bf60953ad4008000000000a5e653cae4b3f0d385f86c2b9d85b46b3f60e0f8d24eab6ea565288df61d06924000007ffffffd93f6e2b360641eb6abf3fab7b437d36e4da3bc867d2f1d0d10c54825109247e18000000080000501595e472afbe7572fa0947a2273f999fe32389cd4707299ca012c46c6fff69400000000007ffb96f2f3f06ba413512fc06493ede5bd0618b021a5e9005bde435c832a9d1d3a50000000000000⟩
private theorem poly1490 : (p1490).test ⟨1,3,5,2⟩ 292 = true := by decide +kernel
private def c1490 : Splits := [(9,[1377, 1379, 1383, 1390, 1404, 1433, 1491, 1607])]
private theorem oj1490 : Curve.complete j1490 10 p1490 :=
  standalone (s := c1490) (by decide +kernel)
private theorem gj1490 : test .joint ⟨1,3,5,2⟩ j1490 :=
  from_curve oj1490 poly1490 (by decide +kernel)
private def cf1490 : Splits := []
private theorem of1490 : Curve.complete f1490 1 p1490 :=
  standalone (s := cf1490) (by decide +kernel)
private theorem gf1490 : test .full ⟨1,3,5,2⟩ f1490 :=
  from_curve of1490 poly1490 (by decide +kernel)
private def cw1490 : Patch := ⟨0,8,0,[]⟩
private theorem ow1490 : Curve.complete w1490 109 p1490 :=
  transfer_sound (w := cw1490) oj1490 (by decide +kernel)
private theorem gw1490 : test .weak ⟨1,3,5,2⟩ w1490 :=
  from_curve ow1490 poly1490 (by decide +kernel)

theorem g1490 : ∀ m, allowed m ⟨1,3,5,2⟩ → test m ⟨1,3,5,2⟩ (select m (Scalar.Kind.key ⟨1,3,5,2⟩))
  | .joint, _ => gj1490
  | .full, _ => gf1490
  | .strong, _ => gf1490
  | .weak, _ => gw1490

private def p1506 : Curve.Power := ⟨7253524645639082175785516655512671270355799910798676174642788568137728000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000a2237dddee358fab1c71ccb79c9d7697199e13000000000000000000007fffffffffffffffffe36914017f3f8e8262f69ab33c6c11a945b2ab52fa000000000000000000008000000000000002267a94037606659a66364a0360cc6354d989aa41b6000f2ff5ebc2baefbfdd0d7fffffffffffe91d684ad621fab4317365e37f0947da061154163e210bf659b08908bf60953ad400800000000091550da410833536f057b29c0d47fb09e340fd857e6a4c92a565288df61d06924000007ffffffdd98a47afa252e3131e5e490b227b0f31c4ca0aa908d1dcedf0c54825109247e1800000008000047edc85212566c04b8153f4706fcf6fe2de885312327e4063fa012c46c6fff69400000000007ffbffe3db0e8be2372c77d88257b7c845aee3c3753d328ead94b3ac832a9d1d3a50000000000000⟩
private theorem poly1506 : (p1506).test ⟨1,3,6,2⟩ 292 = true := by decide +kernel
private def c1506 : Splits := [(6,[1374, 1376, 1380, 1387, 1402, 1431, 1489, 1606])]
private theorem oj1506 : Curve.complete j1506 7 p1506 :=
  standalone (s := c1506) (by decide +kernel)
private theorem gj1506 : test .joint ⟨1,3,6,2⟩ j1506 :=
  from_curve oj1506 poly1506 (by decide +kernel)
private def cf1506 : Splits := []
private theorem of1506 : Curve.complete f1506 1 p1506 :=
  standalone (s := cf1506) (by decide +kernel)
private theorem gf1506 : test .full ⟨1,3,6,2⟩ f1506 :=
  from_curve of1506 poly1506 (by decide +kernel)
private def cw1506 : Patch := ⟨0,5,0,[]⟩
private theorem ow1506 : Curve.complete w1506 110 p1506 :=
  transfer_sound (w := cw1506) oj1506 (by decide +kernel)
private theorem gw1506 : test .weak ⟨1,3,6,2⟩ w1506 :=
  from_curve ow1506 poly1506 (by decide +kernel)

theorem g1506 : ∀ m, allowed m ⟨1,3,6,2⟩ → test m ⟨1,3,6,2⟩ (select m (Scalar.Kind.key ⟨1,3,6,2⟩))
  | .joint, _ => gj1506
  | .full, _ => gf1506
  | .strong, _ => gf1506
  | .weak, _ => gw1506

private def p1602 : Curve.Power := ⟨7253524645639082175785516655512671270355799910798676174642788568137728000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000c664f433fdfa2ec35ba32bc4ccd8cc0dfd8cb1800000000000000000007fffffffffffffffffddb2f77452c6a2c2d61dcf10ccc61c83b353d0586c000000000000000000008000000000000002889070474aa262f3104355870edd517289a150fbaf500f2ff5ebc2baefbfdd0d7fffffffffffe57b33e63602df9747d595eec5d6d08bcd0c6610039b22f659b08908bf60953ad4008000000000a5e653cae4b3f0d385f86c2b9d85b46b3f60e0f8d24eab6ea565288df61d06924000007ffffffd93f6e2b360641eb6abf3fab7b437d36e4da3bc867d2f1d0d10c54825109247e18000000080000501595e472afbe7572fa0947a2273f999fe32389cd4707299ca012c46c6fff69400000000007ffb96f2f3f06ba413512fc06493ede5bd0618b021a5e9005bde435c832a9d1d3a50000000000000⟩
private theorem poly1602 : (p1602).test ⟨1,4,4,2⟩ 292 = true := by decide +kernel
private def c1602 : Splits := [(9,[1377, 1379, 1383, 1390, 1404, 1433, 1491, 1607])]
private theorem oj1602 : Curve.complete j1602 10 p1602 :=
  standalone (s := c1602) (by decide +kernel)
private theorem gj1602 : test .joint ⟨1,4,4,2⟩ j1602 :=
  from_curve oj1602 poly1602 (by decide +kernel)
private def cf1602 : Splits := []
private theorem of1602 : Curve.complete f1602 1 p1602 :=
  standalone (s := cf1602) (by decide +kernel)
private theorem gf1602 : test .full ⟨1,4,4,2⟩ f1602 :=
  from_curve of1602 poly1602 (by decide +kernel)
private def cw1602 : Patch := ⟨0,8,0,[]⟩
private theorem ow1602 : Curve.complete w1602 109 p1602 :=
  transfer_sound (w := cw1602) oj1602 (by decide +kernel)
private theorem gw1602 : test .weak ⟨1,4,4,2⟩ w1602 :=
  from_curve ow1602 poly1602 (by decide +kernel)

theorem g1602 : ∀ m, allowed m ⟨1,4,4,2⟩ → test m ⟨1,4,4,2⟩ (select m (Scalar.Kind.key ⟨1,4,4,2⟩))
  | .joint, _ => gj1602
  | .full, _ => gf1602
  | .strong, _ => gf1602
  | .weak, _ => gw1602

private def p1618 : Curve.Power := ⟨7253524645639082175785516655512671270355799910798676174642788568137728000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000a2237dddee358fab1c71ccb79c9d7697199e13000000000000000000007fffffffffffffffffe36914017f3f8e8262f69ab33c6c11a945b2ab52fa000000000000000000008000000000000002267a94037606659a66364a0360cc6354d989aa41b6000f2ff5ebc2baefbfdd0d7fffffffffffe91d684ad621fab4317365e37f0947da061154163e210bf659b08908bf60953ad400800000000091550da410833536f057b29c0d47fb09e340fd857e6a4c92a565288df61d06924000007ffffffdd98a47afa252e3131e5e490b227b0f31c4ca0aa908d1dcedf0c54825109247e1800000008000047edc85212566c04b8153f4706fcf6fe2de885312327e4063fa012c46c6fff69400000000007ffbffe3db0e8be2372c77d88257b7c845aee3c3753d328ead94b3ac832a9d1d3a50000000000000⟩
private theorem poly1618 : (p1618).test ⟨1,4,5,2⟩ 292 = true := by decide +kernel
private def c1618 : Splits := [(6,[1374, 1376, 1380, 1387, 1402, 1431, 1489, 1606])]
private theorem oj1618 : Curve.complete j1618 7 p1618 :=
  standalone (s := c1618) (by decide +kernel)
private theorem gj1618 : test .joint ⟨1,4,5,2⟩ j1618 :=
  from_curve oj1618 poly1618 (by decide +kernel)
private def cf1618 : Splits := []
private theorem of1618 : Curve.complete f1618 1 p1618 :=
  standalone (s := cf1618) (by decide +kernel)
private theorem gf1618 : test .full ⟨1,4,5,2⟩ f1618 :=
  from_curve of1618 poly1618 (by decide +kernel)
private def cw1618 : Patch := ⟨0,5,0,[]⟩
private theorem ow1618 : Curve.complete w1618 110 p1618 :=
  transfer_sound (w := cw1618) oj1618 (by decide +kernel)
private theorem gw1618 : test .weak ⟨1,4,5,2⟩ w1618 :=
  from_curve ow1618 poly1618 (by decide +kernel)

theorem g1618 : ∀ m, allowed m ⟨1,4,5,2⟩ → test m ⟨1,4,5,2⟩ (select m (Scalar.Kind.key ⟨1,4,5,2⟩))
  | .joint, _ => gj1618
  | .full, _ => gf1618
  | .strong, _ => gf1618
  | .weak, _ => gw1618

private def p1634 : Curve.Power := ⟨2417841548546360725261838885170890423451933303599558724880929522712576000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000029f602829f7afadb9f1579e379760b0abc8fd1800000000000000000007ffffffffffffffffff85fbada393d7e15fa9a7771e4060244f2b08219d800000000000000000000800000000000000096cc3d3fe078cd6b3eb86a2a90e927126326012d3ee55a6551f940e8fa9549af7ffffffffffff995343a7cc05c9b0905bc9d6813ea62bfb216097d8cfc521de58302ea7587139c008000000000299697d46970d3337392530429ae15e2d7b5b35b6381f9e78c770d84a75f0230c000007fffffff5fb48ee3f6c08d253042dd1f8594c3a713fac843dc26deef9aec6d61b030c2a080000000800001541fe3fe5ff0886a9bad1c223f0e4cb93f9f79d7dad95a0f6355b96cecfffcdc00000000007ffecd9c40b98eb573ad3ffae0092b38ef728f9ced9c295effc3b6a9810e345f1370000000000000⟩
private theorem poly1634 : (p1634).test ⟨1,4,6,2⟩ 292 = true := by decide +kernel
private def c1634 : Splits := []
private theorem oj1634 : Curve.complete j1634 6 p1634 :=
  standalone (s := c1634) (by decide +kernel)
private theorem gj1634 : test .joint ⟨1,4,6,2⟩ j1634 :=
  from_curve oj1634 poly1634 (by decide +kernel)
private def cf1634 : Splits := []
private theorem of1634 : Curve.complete f1634 1 p1634 :=
  standalone (s := cf1634) (by decide +kernel)
private theorem gf1634 : test .full ⟨1,4,6,2⟩ f1634 :=
  from_curve of1634 poly1634 (by decide +kernel)
private def cw1634 : Patch := ⟨0,4,0,[(109,[1477, 1478, 1480, 1484, 1493])]⟩
private theorem ow1634 : Curve.complete w1634 110 p1634 :=
  transfer_sound (w := cw1634) oj1634 (by decide +kernel)
private theorem gw1634 : test .weak ⟨1,4,6,2⟩ w1634 :=
  from_curve ow1634 poly1634 (by decide +kernel)

theorem g1634 : ∀ m, allowed m ⟨1,4,6,2⟩ → test m ⟨1,4,6,2⟩ (select m (Scalar.Kind.key ⟨1,4,6,2⟩))
  | .joint, _ => gj1634
  | .full, _ => gf1634
  | .strong, _ => gf1634
  | .weak, _ => gw1634

private def p1746 : Curve.Power := ⟨2417841548546360725261838885170890423451933303599558724880929522712576000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000029f602829f7afadb9f1579e379760b0abc8fd1800000000000000000007ffffffffffffffffff85fbada393d7e15fa9a7771e4060244f2b08219d800000000000000000000800000000000000096cc3d3fe078cd6b3eb86a2a90e927126326012d3ee55a6551f940e8fa9549af7ffffffffffff995343a7cc05c9b0905bc9d6813ea62bfb216097d8cfc521de58302ea7587139c008000000000299697d46970d3337392530429ae15e2d7b5b35b6381f9e78c770d84a75f0230c000007fffffff5fb48ee3f6c08d253042dd1f8594c3a713fac843dc26deef9aec6d61b030c2a080000000800001541fe3fe5ff0886a9bad1c223f0e4cb93f9f79d7dad95a0f6355b96cecfffcdc00000000007ffecd9c40b98eb573ad3ffae0092b38ef728f9ced9c295effc3b6a9810e345f1370000000000000⟩
private theorem poly1746 : (p1746).test ⟨1,5,5,2⟩ 292 = true := by decide +kernel
private def c1746 : Splits := []
private theorem oj1746 : Curve.complete j1746 6 p1746 :=
  standalone (s := c1746) (by decide +kernel)
private theorem gj1746 : test .joint ⟨1,5,5,2⟩ j1746 :=
  from_curve oj1746 poly1746 (by decide +kernel)
private def cf1746 : Splits := []
private theorem of1746 : Curve.complete f1746 1 p1746 :=
  standalone (s := cf1746) (by decide +kernel)
private theorem gf1746 : test .full ⟨1,5,5,2⟩ f1746 :=
  from_curve of1746 poly1746 (by decide +kernel)
private def cw1746 : Patch := ⟨0,4,0,[(109,[1477, 1478, 1480, 1484, 1493])]⟩
private theorem ow1746 : Curve.complete w1746 110 p1746 :=
  transfer_sound (w := cw1746) oj1746 (by decide +kernel)
private theorem gw1746 : test .weak ⟨1,5,5,2⟩ w1746 :=
  from_curve ow1746 poly1746 (by decide +kernel)

theorem g1746 : ∀ m, allowed m ⟨1,5,5,2⟩ → test m ⟨1,5,5,2⟩ (select m (Scalar.Kind.key ⟨1,5,5,2⟩))
  | .joint, _ => gj1746
  | .full, _ => gf1746
  | .strong, _ => gf1746
  | .weak, _ => gw1746

private def p1762 : Curve.Power := ⟨7253524645639082175785516655512671270355799910798676174642788568137728000000,0x8000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000059a09131ceac517a9e0f0e9d3c26cba951c0d6000000000000000000007fffffffffffffffffeed54d1bd83166017ca831f81bb7fbf46a70614816000000000000000000008000000000000001624edb7bccce6ae9121c32fc04aa8719795a5ccdc3600f2ff5ebc2baefbfdd0d7ffffffffffff061d114166030ee04af05ccf16e3676781b3022b32cddf659b08908bf60953ad4008000000000683281566821bdfdc5163f7ceccc88472b01369ed6a18edaa565288df61d06924000007ffffffe64b111a826306bcc0332e5b1ff0186b8b316a6ee20175cafb0c54825109247e18000000080000379e2d2d51a3c723424bab45d0a865c749f3487fcee99dbf85a012c46c6fff69400000000007ffcd1c5a94acc5e7ee30808bddf4b8d570079ea1c6bc5ab5101944c832a9d1d3a50000000000000⟩
private theorem poly1762 : (p1762).test ⟨1,5,6,2⟩ 292 = true := by decide +kernel
private def c1762 : Splits := []
private theorem oj1762 : Curve.complete j1762 5 p1762 :=
  standalone (s := c1762) (by decide +kernel)
private theorem gj1762 : test .joint ⟨1,5,6,2⟩ j1762 :=
  from_curve oj1762 poly1762 (by decide +kernel)
private def cf1762 : Splits := []
private theorem of1762 : Curve.complete f1762 1 p1762 :=
  standalone (s := cf1762) (by decide +kernel)
private theorem gf1762 : test .full ⟨1,5,6,2⟩ f1762 :=
  from_curve of1762 poly1762 (by decide +kernel)
private def cw1762 : Patch := ⟨0,3,0,[]⟩
private theorem ow1762 : Curve.complete w1762 111 p1762 :=
  transfer_sound (w := cw1762) oj1762 (by decide +kernel)
private theorem gw1762 : test .weak ⟨1,5,6,2⟩ w1762 :=
  from_curve ow1762 poly1762 (by decide +kernel)

theorem g1762 : ∀ m, allowed m ⟨1,5,6,2⟩ → test m ⟨1,5,6,2⟩ (select m (Scalar.Kind.key ⟨1,5,6,2⟩))
  | .joint, _ => gj1762
  | .full, _ => gf1762
  | .strong, _ => gf1762
  | .weak, _ => gw1762

private def p1890 : Curve.Power := ⟨7253524645639082175785516655512671270355799910798676174642788568137728000000,0x80000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000355f1adbbee7b2625eddaf900beb76326dd237800000000000000000007ffffffffffffffffff48b69a904aa51c10980fd9a8b5df119fccf3c42a40000000000000000000080000000000000010038ff37f8326d90680f2778569998fbc942b613ca100f2ff5ebc2baefbfdd0d7ffffffffffff4040578b67f4c0aee4cd5c1aaa0adc4b1201e28edb2c6f659b08908bf60953ad400800000000053a13b2f93f102612f7585ed5c8ecee5cee1532b82bd2ffea565288df61d06924000007ffffffeaa4476a4681f3028759d34056d44c27c2a3cf510abba1c9090c54825109247e180000000800002f765f9af14a74b28766e145357e1d2bd7f8aa2724ca7a9c28a012c46c6fff69400000000007ffd3ab69068ec9ca2be5020dba3156fdfa944fd70030f39a2b8049c832a9d1d3a50000000000000⟩
private theorem poly1890 : (p1890).test ⟨1,6,6,2⟩ 292 = true := by decide +kernel
private def c1890 : Splits := []
private theorem oj1890 : Curve.complete j1890 4 p1890 :=
  standalone (s := c1890) (by decide +kernel)
private theorem gj1890 : test .joint ⟨1,6,6,2⟩ j1890 :=
  from_curve oj1890 poly1890 (by decide +kernel)
private def cf1890 : Splits := []
private theorem of1890 : Curve.complete f1890 1 p1890 :=
  standalone (s := cf1890) (by decide +kernel)
private theorem gf1890 : test .full ⟨1,6,6,2⟩ f1890 :=
  from_curve of1890 poly1890 (by decide +kernel)
private def cw1890 : Patch := ⟨0,2,0,[(110,[1485, 1494])]⟩
private theorem ow1890 : Curve.complete w1890 111 p1890 :=
  transfer_sound (w := cw1890) oj1890 (by decide +kernel)
private theorem gw1890 : test .weak ⟨1,6,6,2⟩ w1890 :=
  from_curve ow1890 poly1890 (by decide +kernel)

theorem g1890 : ∀ m, allowed m ⟨1,6,6,2⟩ → test m ⟨1,6,6,2⟩ (select m (Scalar.Kind.key ⟨1,6,6,2⟩))
  | .joint, _ => gj1890
  | .full, _ => gf1890
  | .strong, _ => gf1890
  | .weak, _ => gw1890

end T22.Rank.Direct.Second
