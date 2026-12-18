import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p65 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e5200800000000000000000000000000000000000000007047ac0000534d14b1b7b0c23a9beffe36000007fffffffffffffffffffffffffffffffffffffe121396d3ff1fe00099418fd3b90d2dbbbd3f000008000000000000000000000000000000000002025d0d9dc5a59e25c12dfd7c96949b726e120c80fab8000000000000000000000000000000001079172ded3ad2e54fe8b106fb78c00ecaad4da5370a8007ffffffffffffffffffffffffffffffb414f306d55bed70d08deb483ce05d42d170614e688c00000800000000000000000000000000008eceb824015ca95e670029a5d713d26d5a399ad0936c00000007ffffffffffffffffffffffffff858a62d6e1e69011e7cc8ceee0cef23d70076e64d400000000000800000000000000000000000009af49847bfce5fd6fa32d2a874cd920192536f80ca000000000000⟩
private theorem poly65 : (p65).test ⟨0,0,4,1⟩ 292 = true := by decide +kernel
private def c65 : Splits := []
private theorem oj65 : Curve.complete j65 491 p65 :=
  standalone (s := c65) (by decide +kernel)
private theorem gj65 : test .joint ⟨0,0,4,1⟩ j65 :=
  from_curve oj65 poly65 (by decide +kernel)
private def cf65 : Patch := ⟨1,257,234,[]⟩
private theorem of65 : Curve.complete f65 258 p65 :=
  transfer_sound (w := cf65) oj65 (by decide +kernel)
private theorem gf65 : test .full ⟨0,0,4,1⟩ f65 :=
  from_curve of65 poly65 (by decide +kernel)

theorem g65 : ∀ m, allowed m ⟨0,0,4,1⟩ → test m ⟨0,0,4,1⟩ (select m (Scalar.Kind.key ⟨0,0,4,1⟩))
  | .joint, _ => gj65
  | .full, _ => gf65
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p66 : Curve.Power := ⟨153743125890096049540428428029248653854712528896000000,0x80000000000000000000000000000000000000000000000285555d76d0d6e23fd80d2ea9e7def7e07fffffffffffffffffffffffffffffffffffffffffffc1f554c04546c1a8f99fb8e93819b534c6008000000000000000000000000000000000000000023ed98b99b1a1a69e5b754b8be33faaa12000007ffffffffffffffffffffffffffffffffffffff8155449360c46a31b3f1dce16859b9e93f15000007ffffffffffffffffffffffffffffffffffff1b0b1c0d9d52d8b4e28502fa8cdc33d0cf5b59805398000000000000000000000000000000000e45fcb10218d9140e649b04198f955a438f19e1bd038007ffffffffffffffffffffffffffffffcb00f8ae30a140c436a1e0b795e1346b9b2575c4cd8400000800000000000000000000000000005eff3bfc79de39fdda4991aa7151ce24736888f0312400000007fffffffffffffffffffffffffface8b1b9128e08de5a06c8c6ca149469d0027a219c0000000000080000000000000000000000001c47bf57b694e82387af485e44ac6bf55db71252aee000000000000⟩
private theorem poly66 : (p66).test ⟨0,0,4,2⟩ 292 = true := by decide +kernel
private def c66 : Splits := []
private theorem oj66 : Curve.complete j66 303 p66 :=
  standalone (s := c66) (by decide +kernel)
private theorem gj66 : test .joint ⟨0,0,4,2⟩ j66 :=
  from_curve oj66 poly66 (by decide +kernel)
private def cf66 : Patch := ⟨80,255,46,[(0,[553, 573, 583, 588, 590, 591]),(337,[931, 933, 938, 947, 965, 1001, 1073, 1217])]⟩
private theorem of66 : Curve.complete f66 338 p66 :=
  transfer_sound (w := cf66) oj66 (by decide +kernel)
private theorem gf66 : test .full ⟨0,0,4,2⟩ f66 :=
  from_curve of66 poly66 (by decide +kernel)

theorem g66 : ∀ m, allowed m ⟨0,0,4,2⟩ → test m ⟨0,0,4,2⟩ (select m (Scalar.Kind.key ⟨0,0,4,2⟩))
  | .joint, _ => gj66
  | .full, _ => gf66
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p67 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e5200800000000000000000000000000000000000000006749e859a2495166b0944b923a9beffe36000007fffffffffffffffffffffffffffffffffffffef5ec04a0457a9d299e699d74b90d2dbbbd3f000007fffffffffffffffffffffffffffffffffff89fe59ab3ea4b76178df01462b6949b726e120c80fab800000000000000000000000000000000452ad4f81f5a43930672f1119de4c00ecaad4da5370a8007ffffffffffffffffffffffffffffff0df0e10e4e6b9728773d59054666dd42d170614e688c0000080000000000000000000000000001ab2cafc6d9d8b294b6b94058d0d7026d5a399ad0936c00000007fffffffffffffffffffffffffe87e9c77f8d6da524345c27b9dbac883d70076e64d40000000000080000000000000000000000009fff3289cb808ad7be78850b14bdaea0192536f80ca000000000000⟩
private theorem poly67 : (p67).test ⟨0,0,4,3⟩ 292 = true := by decide +kernel
private def c67 : Splits := [(320,[1087, 1094, 1107, 1134, 1188, 1296])]
private theorem oj67 : Curve.complete j67 321 p67 :=
  standalone (s := c67) (by decide +kernel)
private theorem gj67 : test .joint ⟨0,0,4,3⟩ j67 :=
  from_curve oj67 poly67 (by decide +kernel)
private def cf67 : Patch := ⟨114,310,9,[]⟩
private theorem of67 : Curve.complete f67 429 p67 :=
  transfer_sound (w := cf67) oj67 (by decide +kernel)
private theorem gf67 : test .full ⟨0,0,4,3⟩ f67 :=
  from_curve of67 poly67 (by decide +kernel)

theorem g67 : ∀ m, allowed m ⟨0,0,4,3⟩ → test m ⟨0,0,4,3⟩ (select m (Scalar.Kind.key ⟨0,0,4,3⟩))
  | .joint, _ => gj67
  | .full, _ => gf67
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p68 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e52008000000000000000000000000000000000000000062cb06867344538fb00298fa3a9beffe36000007ffffffffffffffffffffffffffffffffffffff67d83b8668a7fbbe20fda445390d2dbbbd3f000007fffffffffffffffffffffffffffffffffff3eea9e13efc9e621074511fd5c6949b726e120c80fab8000000000000000000000000000000005f83b3dd3869fbe9e1b81116ef1ac00ecaad4da5370a8007fffffffffffffffffffffffffffffebaded8120af36c044a950fe3cb2a1d42d170614e688c0000080000000000000000000000000002395bab984616b72fde95cbb24db89a6d5a399ad0936c00000007fffffffffffffffffffffffffe091979d3e3312fad5aa3f51f591b533d70076e64d4000000000008000000000000000000000000eb27270c73425d44e5e330fb5b761960192536f80ca000000000000⟩
private theorem poly68 : (p68).test ⟨0,0,4,4⟩ 292 = true := by decide +kernel
private def c68 : Splits := [(0,[543, 679, 747, 781, 798])]
private theorem oj68 : Curve.complete j68 347 p68 :=
  standalone (s := c68) (by decide +kernel)
private theorem gj68 : test .joint ⟨0,0,4,4⟩ j68 :=
  from_curve oj68 poly68 (by decide +kernel)
private def cf68 : Patch := ⟨131,343,2,[(0,[616, 651, 668, 677, 681])]⟩
private theorem of68 : Curve.complete f68 479 p68 :=
  transfer_sound (w := cf68) oj68 (by decide +kernel)
private theorem gf68 : test .full ⟨0,0,4,4⟩ f68 :=
  from_curve of68 poly68 (by decide +kernel)

theorem g68 : ∀ m, allowed m ⟨0,0,4,4⟩ → test m ⟨0,0,4,4⟩ (select m (Scalar.Kind.key ⟨0,0,4,4⟩))
  | .joint, _ => gj68
  | .full, _ => gf68
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p80 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e52008000000000000000000000000000000000000000073d5474d93e752c1a6550e063a9beffe36000007fffffffffffffffffffffffffffffffffffffdb360a730c43dfda02f57dcfcb90d2dbbbd3f0000080000000000000000000000000000000000061fe1b7cb187b013815f8d2fde6949b726e120c80fab7fffffffffffffffffffffffffffffffff81fb48bb891656d822f5505e2bec00ecaad4da5370a800800000000000000000000000000000003fe2f4be48f647324e2a599ffb55d42d170614e688c00000800000000000000000000000000000568f47b9709f03dec0efd2ac3938a6d5a399ad0936c0000000800000000000000000000000000021f34d8c020451ad45cbee10c4e633d70076e64d4000000000007ffffffffffffffffffffffff9e38dabfc86da4256e203df0052cb2a0192536f80ca000000000000⟩
private theorem poly80 : (p80).test ⟨0,0,5,0⟩ 292 = true := by decide +kernel
private def c80 : Splits := []
private theorem oj80 : Curve.complete j80 709 p80 :=
  standalone (s := c80) (by decide +kernel)
private theorem gj80 : test .joint ⟨0,0,5,0⟩ j80 :=
  from_curve oj80 poly80 (by decide +kernel)
private theorem of80 : Curve.complete f80 709 p80 :=
  oj80
private theorem gf80 : test .full ⟨0,0,5,0⟩ f80 :=
  from_curve of80 poly80 (by decide +kernel)

theorem g80 : ∀ m, allowed m ⟨0,0,5,0⟩ → test m ⟨0,0,5,0⟩ (select m (Scalar.Kind.key ⟨0,0,5,0⟩))
  | .joint, _ => gj80
  | .full, _ => gf80
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p81 : Curve.Power := ⟨153743125890096049540428428029248653854712528896000000,0x80000000000000000000000000000000000000000000000285555d76d0d6e23fd80d2ea9e7def7e07fffffffffffffffffffffffffffffffffffffffffffc1f554c04546c1a8f99fb8e93819b534c60080000000000000000000000000000000000000000251ccc7e21a0c6f8e1ebc924be33faaa12000007ffffffffffffffffffffffffffffffffffffff61c44a07a2791ebc3b4ea1446859b9e93f150000080000000000000000000000000000000000007a3754c76399f9bafec89f7afcdc33d0cf5b5980539800000000000000000000000000000000062831259b35b496c9d17c591151955a438f19e1bd038007ffffffffffffffffffffffffffffffe5a40cc535b2686fa81374282c28346b9b2575c4cd8400000800000000000000000000000000003132a56f0117fc485bf92d816ad1b624736888f0312400000007ffffffffffffffffffffffffffd66fa2645ca14536a8e18417833f0f69d0027a219c000000000007fffffffffffffffffffffffff8759a6b7aba7cdb872e4df56ea1b4755db71252aee000000000000⟩
private theorem poly81 : (p81).test ⟨0,0,5,1⟩ 292 = true := by decide +kernel
private def c81 : Splits := []
private theorem oj81 : Curve.complete j81 450 p81 :=
  standalone (s := c81) (by decide +kernel)
private theorem gj81 : test .joint ⟨0,0,5,1⟩ j81 :=
  from_curve oj81 poly81 (by decide +kernel)
private def cf81 : Patch := ⟨1,216,234,[]⟩
private theorem of81 : Curve.complete f81 217 p81 :=
  transfer_sound (w := cf81) oj81 (by decide +kernel)
private theorem gf81 : test .full ⟨0,0,5,1⟩ f81 :=
  from_curve of81 poly81 (by decide +kernel)

theorem g81 : ∀ m, allowed m ⟨0,0,5,1⟩ → test m ⟨0,0,5,1⟩ (select m (Scalar.Kind.key ⟨0,0,5,1⟩))
  | .joint, _ => gj81
  | .full, _ => gf81
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p82 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e5200800000000000000000000000000000000000000006ad783a735dd5713a531a8d63a9beffe36000007fffffffffffffffffffffffffffffffffffffe973914fd0a98bac9347fea9db90d2dbbbd3f000007fffffffffffffffffffffffffffffffffffcbd6a44e13d20d929e2bae9e406949b726e120c80fab8000000000000000000000000000000002cd17255eab0d61b38b99510852ac00ecaad4da5370a8007ffffffffffffffffffffffffffffff5dda1d535d9f0e2acb921357093bdd42d170614e688c000008000000000000000000000000000121c6ec1e6f85f9743bc813ddbd56ba6d5a399ad0936c00000007ffffffffffffffffffffffffff047e99816ba75a2d20ec59ac072bf93d70076e64d40000000000080000000000000000000000003488c3c517f148ffbcf595d0929d8820192536f80ca000000000000⟩
private theorem poly82 : (p82).test ⟨0,0,5,2⟩ 292 = true := by decide +kernel
private def c82 : Splits := [(460,[818, 821, 826, 837, 859, 902, 989, 1163])]
private theorem oj82 : Curve.complete j82 461 p82 :=
  standalone (s := c82) (by decide +kernel)
private theorem gj82 : test .joint ⟨0,0,5,2⟩ j82 :=
  from_curve oj82 poly82 (by decide +kernel)
private def cf82 : Patch := ⟨1,300,159,[]⟩
private theorem of82 : Curve.complete f82 306 p82 :=
  transfer_sound (w := cf82) oj82 (by decide +kernel)
private theorem gf82 : test .full ⟨0,0,5,2⟩ f82 :=
  from_curve of82 poly82 (by decide +kernel)

theorem g82 : ∀ m, allowed m ⟨0,0,5,2⟩ → test m ⟨0,0,5,2⟩ (select m (Scalar.Kind.key ⟨0,0,5,2⟩))
  | .joint, _ => gj82
  | .full, _ => gf82
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p83 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e5200800000000000000000000000000000000000000006658a1d406d8593ca49ff63e3a9beffe36000007ffffffffffffffffffffffffffffffffffffff09254be32dc6195db713f16e390d2dbbbd3f000007fffffffffffffffffffffffffffffffffff80c2e8b6c4f73c522c91bf55716949b726e120c80fab800000000000000000000000000000000472a513b03c08e7213feb515d660c00ecaad4da5370a8007ffffffffffffffffffffffffffffff0ac814571a26e3069ee9ca358dff1d42d170614e688c0000080000000000000000000000000001aff5e7efdbc3fe0f63a49f373a38526d5a399ad0936c00000007fffffffffffffffffffffffffe85ae4bd5c16ae4b647342711849ac43d70076e64d40000000000080000000000000000000000007fb0b847bfb31b6ce46041c0d955f2e0192536f80ca000000000000⟩
private theorem poly83 : (p83).test ⟨0,0,5,3⟩ 292 = true := by decide +kernel
private def c83 : Splits := [(40,[307, 308, 311, 317, 328, 351, 397, 489]),(341,[977, 981, 989, 1006, 1040, 1107, 1242])]
private theorem oj83 : Curve.complete j83 342 p83 :=
  standalone (s := c83) (by decide +kernel)
private theorem gj83 : test .joint ⟨0,0,5,3⟩ j83 :=
  from_curve oj83 poly83 (by decide +kernel)
private def cf83 : Patch := ⟨86,298,42,[(0,[562, 575, 582, 585, 587])]⟩
private theorem of83 : Curve.complete f83 390 p83 :=
  transfer_sound (w := cf83) oj83 (by decide +kernel)
private theorem gf83 : test .full ⟨0,0,5,3⟩ f83 :=
  from_curve of83 poly83 (by decide +kernel)

theorem g83 : ∀ m, allowed m ⟨0,0,5,3⟩ → test m ⟨0,0,5,3⟩ (select m (Scalar.Kind.key ⟨0,0,5,3⟩))
  | .joint, _ => gj83
  | .full, _ => gf83
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p84 : Curve.Power := ⟨153743125890096049540428428029248653854712528896000000,0x80000000000000000000000000000000000000000000000285555d76d0d6e23fd80d2ea9e7def7e07fffffffffffffffffffffffffffffffffffffffffffc1f554c04546c1a8f99fb8e93819b534c60080000000000000000000000000000000000000000209deaaaf29bc921e15a168cbe33faaa12000007ffffffffffffffffffffffffffffffffffffffd3b080edc5a67d50bde2a814e859b9e93f15000007fffffffffffffffffffffffffffffffffffbc8fb9b5275ece5b3e529aaee0cdc33d0cf5b59805398000000000000000000000000000000002081100ab4456ceda5169c5e6287955a438f19e1bd038007ffffffffffffffffffffffffffffff929203c8f23a3d4b7b6b2b06b0eb746b9b2575c4cd840000080000000000000000000000000000bf61a1406d5600e383d5b8dae7b34e24736888f0312400000007ffffffffffffffffffffffffff579f54b8b264cfbfcf29517d00adda69d0027a219c000000000008000000000000000000000000439d8eee227c4f48ae98f9e5b55a1f355db71252aee000000000000⟩
private theorem poly84 : (p84).test ⟨0,0,5,4⟩ 292 = true := by decide +kernel
private def c84 : Splits := []
private theorem oj84 : Curve.complete j84 352 p84 :=
  standalone (s := c84) (by decide +kernel)
private theorem gj84 : test .joint ⟨0,0,5,4⟩ j84 :=
  from_curve oj84 poly84 (by decide +kernel)
private def cf84 : Patch := ⟨110,336,14,[]⟩
private theorem of84 : Curve.complete f84 452 p84 :=
  transfer_sound (w := cf84) oj84 (by decide +kernel)
private theorem gf84 : test .full ⟨0,0,5,4⟩ f84 :=
  from_curve of84 poly84 (by decide +kernel)

theorem g84 : ∀ m, allowed m ⟨0,0,5,4⟩ → test m ⟨0,0,5,4⟩ (select m (Scalar.Kind.key ⟨0,0,5,4⟩))
  | .joint, _ => gj84
  | .full, _ => gf84
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
