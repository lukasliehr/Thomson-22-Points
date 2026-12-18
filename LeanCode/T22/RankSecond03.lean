import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p96 : Curve.Power := ⟨153743125890096049540428428029248653854712528896000000,0x80000000000000000000000000000000000000000000000285555d76d0d6e23fd80d2ea9e7def7e07fffffffffffffffffffffffffffffffffffffffffffc1f554c04546c1a8f99fb8e93819b534c60080000000000000000000000000000000000000000264c0042a8277387de203d90be33faaa12000007ffffffffffffffffffffffffffffffffffffff42334f7be42dd346c2ab65a76859b9e93f15000008000000000000000000000000000000000001d9638d8129e11ac11b0c3bfb6cdc33d0cf5b59805397fffffffffffffffffffffffffffffffffe0a659a34529019853e5dae0913955a438f19e1bd038008000000000000000000000000000000004720dc3ac3901b19850798c26f346b9b2575c4cd84000008000000000000000000000000000003660ee18851be92dda8c95864519e24736888f0312400000007fffffffffffffffffffffffffffff6930fa6b4818ef7bc3f683c698a69d0027a219c000000000007ffffffffffffffffffffffffd4a3757f3ee0119386ad538c9896fcf55db71252aee000000000000⟩
private theorem poly96 : (p96).test ⟨0,0,6,0⟩ 292 = true := by decide +kernel
private def c96 : Splits := []
private theorem oj96 : Curve.complete j96 711 p96 :=
  standalone (s := c96) (by decide +kernel)
private theorem gj96 : test .joint ⟨0,0,6,0⟩ j96 :=
  from_curve oj96 poly96 (by decide +kernel)
private theorem of96 : Curve.complete f96 711 p96 :=
  oj96
private theorem gf96 : test .full ⟨0,0,6,0⟩ f96 :=
  from_curve of96 poly96 (by decide +kernel)

theorem g96 : ∀ m, allowed m ⟨0,0,6,0⟩ → test m ⟨0,0,6,0⟩ (select m (Scalar.Kind.key ⟨0,0,6,0⟩))
  | .joint, _ => gj96
  | .full, _ => gf96
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p97 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e5200800000000000000000000000000000000000000006e651ef4c9715cc099cf061a3a9beffe36000007fffffffffffffffffffffffffffffffffffffe38862559cfb6d868ca9637c6b90d2dbbbd3f000008000000000000000000000000000000000000daeeef0e8ff63c3c3785bf6556949b726e120c80fab80000000000000000000000000000000014780fb3b60768a36b00390f6c70c00ecaad4da5370a8007ffffffffffffffffffffffffffffffadc359986cd2852d1fe6cda8cc10dd42d170614e688c00000800000000000000000000000000009861287605334053c0d6e762a9d6726d5a399ad0936c00000007ffffffffffffffffffffffffff81136b8349e10f360d7c8b9e32ab6a3d70076e64d4000000000007ffffffffffffffffffffffffc912550064620727bb72a696107d61a0192536f80ca000000000000⟩
private theorem poly97 : (p97).test ⟨0,0,6,1⟩ 292 = true := by decide +kernel
private def c97 : Splits := [(429,[664, 670, 683, 708, 759, 861, 1064])]
private theorem oj97 : Curve.complete j97 430 p97 :=
  standalone (s := c97) (by decide +kernel)
private theorem gj97 : test .joint ⟨0,0,6,1⟩ j97 :=
  from_curve oj97 poly97 (by decide +kernel)
private def cf97 : Patch := ⟨1,196,234,[]⟩
private theorem of97 : Curve.complete f97 197 p97 :=
  transfer_sound (w := cf97) oj97 (by decide +kernel)
private theorem gf97 : test .full ⟨0,0,6,1⟩ f97 :=
  from_curve of97 poly97 (by decide +kernel)

theorem g97 : ∀ m, allowed m ⟨0,0,6,1⟩ → test m ⟨0,0,6,1⟩ (select m (Scalar.Kind.key ⟨0,0,6,1⟩))
  | .joint, _ => gj97
  | .full, _ => gf97
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p98 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e52008000000000000000000000000000000000000000069e63d219a6c5ee9993d53823a9beffe36000007fffffffffffffffffffffffffffffffffffffeaa725c3ff2e436fd4d2a3e97390d2dbbbd3f000007fffffffffffffffffffffffffffffffffffc29b33599a24928351de6cad866949b726e120c80fab8000000000000000000000000000000002ed0ee98cf1720fa46455914bda6c00ecaad4da5370a8007ffffffffffffffffffffffffffffff5ab1509c295a5a08f33e848750d41d42d170614e688c000008000000000000000000000000000126902447717144eee8b372bc26b80a6d5a399ad0936c00000007ffffffffffffffffffffffffff02431dd79fa499bf33c45903b01a353d70076e64d4000000000008000000000000000000000000143a49830c23d994e2dd52865735cc60192536f80ca000000000000⟩
private theorem poly98 : (p98).test ⟨0,0,6,2⟩ 292 = true := by decide +kernel
private def c98 : Splits := [(495,[753, 756, 762, 774, 798, 846, 941, 1131])]
private theorem oj98 : Curve.complete j98 496 p98 :=
  standalone (s := c98) (by decide +kernel)
private theorem gj98 : test .joint ⟨0,0,6,2⟩ j98 :=
  from_curve oj98 poly98 (by decide +kernel)
private def cf98 : Patch := ⟨1,235,259,[]⟩
private theorem of98 : Curve.complete f98 241 p98 :=
  transfer_sound (w := cf98) oj98 (by decide +kernel)
private theorem gf98 : test .full ⟨0,0,6,2⟩ f98 :=
  from_curve of98 poly98 (by decide +kernel)

theorem g98 : ∀ m, allowed m ⟨0,0,6,2⟩ → test m ⟨0,0,6,2⟩ (select m (Scalar.Kind.key ⟨0,0,6,2⟩))
  | .joint, _ => gj98
  | .full, _ => gf98
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p99 : Curve.Power := ⟨153743125890096049540428428029248653854712528896000000,0x80000000000000000000000000000000000000000000000285555d76d0d6e23fd80d2ea9e7def7e07fffffffffffffffffffffffffffffffffffffffffffc1f554c04546c1a8f99fb8e93819b534c6008000000000000000000000000000000000000000021cd1e6f792275b0dd8e8af8be33faaa12000007ffffffffffffffffffffffffffffffffffffffb41f8662075b31db453f6c77e859b9e93f15000007fffffffffffffffffffffffffffffffffffd2827d40c3c3406ba016d476e7cdc33d0cf5b59805398000000000000000000000000000000001863447f4d62487060837db35a49955a438f19e1bd038007ffffffffffffffffffffffffffffffad3517dff74b64f6ecdcbe774732746b9b2575c4cd84000008000000000000000000000000000091950ab2f48fc32e058554b1e1333624736888f0312400000007ffffffffffffffffffffffffff81264563fc780c181e040ccdb9d85569d0027a219c0000000000080000000000000000000000001fcb6a01e6a1e400ae17ff7cdf4f67b55db71252aee000000000000⟩
private theorem poly99 : (p99).test ⟨0,0,6,3⟩ 292 = true := by decide +kernel
private def c99 : Splits := [(93,[362, 365, 371, 384, 410, 461]),(410,[889, 899, 919, 958, 1037, 1195])]
private theorem oj99 : Curve.complete j99 411 p99 :=
  standalone (s := c99) (by decide +kernel)
private theorem gj99 : test .joint ⟨0,0,6,3⟩ j99 :=
  from_curve oj99 poly99 (by decide +kernel)
private def cf99 : Patch := ⟨30,314,95,[(348,[885, 887, 892, 902, 921, 960, 1038, 1194])]⟩
private theorem of99 : Curve.complete f99 349 p99 :=
  transfer_sound (w := cf99) oj99 (by decide +kernel)
private theorem gf99 : test .full ⟨0,0,6,3⟩ f99 :=
  from_curve of99 poly99 (by decide +kernel)

theorem g99 : ∀ m, allowed m ⟨0,0,6,3⟩ → test m ⟨0,0,6,3⟩ (select m (Scalar.Kind.key ⟨0,0,6,3⟩))
  | .joint, _ => gj99
  | .full, _ => gf99
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p100 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e52008000000000000000000000000000000000000000060e8797b3c62633b9819ee523a9beffe36000007ffffffffffffffffffffffffffffffffffffff8e4aca0c393ef42652524c38390d2dbbbd3f000007fffffffffffffffffffffffffffffffffff2c73bc2afc6ef0026eaa8e1be86949b726e120c80fab8000000000000000000000000000000006382ac63013691a7fccf991f6012c00ecaad4da5370a8007fffffffffffffffffffffffffffffeb48d3ea3a26a03c099edf2445a5a9d42d170614e688c000008000000000000000000000000000242ee1bea49ed4e25386c896f207b3a6d5a399ad0936c00000007fffffffffffffffffffffffffe04a282804b2baed18053f3ceaaf7cb3d70076e64d4000000000008000000000000000000000000aa8a32885ba77e6f31b2aa66e4a6a1e0192536f80ca000000000000⟩
private theorem poly100 : (p100).test ⟨0,0,6,4⟩ 292 = true := by decide +kernel
private def c100 : Splits := []
private theorem oj100 : Curve.complete j100 367 p100 :=
  standalone (s := c100) (by decide +kernel)
private theorem gj100 : test .joint ⟨0,0,6,4⟩ j100 :=
  from_curve oj100 poly100 (by decide +kernel)
private def cf100 : Patch := ⟨89,324,41,[(0,[566, 576, 581, 584]),(418,[1005, 1007, 1011, 1019, 1035, 1066, 1129, 1255])]⟩
private theorem of100 : Curve.complete f100 419 p100 :=
  transfer_sound (w := cf100) oj100 (by decide +kernel)
private theorem gf100 : test .full ⟨0,0,6,4⟩ f100 :=
  from_curve of100 poly100 (by decide +kernel)

theorem g100 : ∀ m, allowed m ⟨0,0,6,4⟩ → test m ⟨0,0,6,4⟩ (select m (Scalar.Kind.key ⟨0,0,6,4⟩))
  | .joint, _ => gj100
  | .full, _ => gf100
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p144 : Curve.Power := ⟨1229945007120768396323427424233989230837700231168000000,0x80000000000000000000000000000000000000000000000a7d66f8e7ab52a0cd85fdc11203a899007fffffffffffffffffffffffffffffffffffffffffff0f9dafff445c18460d6947c82d0f312a0000800000000000000000000000000000000000000008cb193deffed45d9e74609136d5e07fc97400007fffffffffffffffffffffffffffffffffffffd4d0572b52118a94df1831cacb4730dab55e80000080000000000000000000000000000000000075f042409ef7d4fa9c337dcd261919349894d802689d7fffffffffffffffffffffffffffffffff5275555ddb6bb94fea6e7ac3a5b225a7d84f548126f0008000000000000000000000000000000078494292387168a70c0f927aa40baa81e01358b9974000007ffffffffffffffffffffffffffffff21ba877c4c1e2c9a9d6a5331fcb62d4af3df095fb000000008000000000000000000000000000eadf70db955f68d44c01c8e351c2d2b8a6599696e000000000007ffffffffffffffffffffffffd02b0730408ce6e990bcf0b229711b67bbf03e560c0000000000000⟩
private theorem poly144 : (p144).test ⟨0,1,1,0⟩ 292 = true := by decide +kernel
private def c144 : Splits := []
private theorem oj144 : Curve.complete j144 482 p144 :=
  standalone (s := c144) (by decide +kernel)
private theorem gj144 : test .joint ⟨0,1,1,0⟩ j144 :=
  from_curve oj144 poly144 (by decide +kernel)
private theorem of144 : Curve.complete f144 482 p144 :=
  oj144
private theorem gf144 : test .full ⟨0,1,1,0⟩ f144 :=
  from_curve of144 poly144 (by decide +kernel)

theorem g144 : ∀ m, allowed m ⟨0,1,1,0⟩ → test m ⟨0,1,1,0⟩ (select m (Scalar.Kind.key ⟨0,1,1,0⟩))
  | .joint, _ => gj144
  | .full, _ => gf144
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p145 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x80000000000000000000000000000000000000000000001f7834eab701f7e26891f943360af9cb007ffffffffffffffffffffffffffffffffffffffffffd2ed90ffdcd1448d2283bd758872d937e000080000000000000000000000000000000000000001821dad03879fe2d5b144867a481a17f5c5c00007fffffffffffffffffffffffffffffffffffffb76720f507cb4f08de9298c8a1d59290201b8000007fffffffffffffffffffffffffffffffffff0932ea076610f4ec47caff20fa4b4b9dc9be880739d7800000000000000000000000000000000b23cf72a61a1f575d61db72f38c1670f788edfd8374d0007fffffffffffffffffffffffffffffd7dfd74994ed3ea7ded00a26b24dc2ff85a03a0a2cc5c00000800000000000000000000000000046edd0e21d6d47f5f0ebc99c57d02e287e0db9d1c1f1000000007fffffffffffffffffffffffffc358777cbda1e37f1007ec0d68acadf829f30cc3c4a000000000008000000000000000000000001c9c0b9a5ffb54825ed8c3198b216a83733d0bb02240000000000000⟩
private theorem poly145 : (p145).test ⟨0,1,1,1⟩ 292 = true := by decide +kernel
private def c145 : Splits := [(176,[1065, 1068, 1074, 1086, 1111, 1160, 1259, 1358, 1407, 1432, 1444, 1450])]
private theorem oj145 : Curve.complete j145 190 p145 :=
  standalone (s := c145) (by decide +kernel)
private theorem gj145 : test .joint ⟨0,1,1,1⟩ j145 :=
  from_curve oj145 poly145 (by decide +kernel)
private def cf145 : Patch := ⟨99,177,13,[]⟩
private theorem of145 : Curve.complete f145 276 p145 :=
  transfer_sound (w := cf145) oj145 (by decide +kernel)
private theorem gf145 : test .full ⟨0,1,1,1⟩ f145 :=
  from_curve of145 poly145 (by decide +kernel)

theorem g145 : ∀ m, allowed m ⟨0,1,1,1⟩ → test m ⟨0,1,1,1⟩ (select m (Scalar.Kind.key ⟨0,1,1,1⟩))
  | .joint, _ => gj145
  | .full, _ => gf145
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p146 : Curve.Power := ⟨3689835021362305188970282272701967692513100693504000000,0x80000000000000000000000000000000000000000000001f7834eab701f7e26891f943360af9cb007ffffffffffffffffffffffffffffffffffffffffffd2ed90ffdcd1448d2283bd758872d937e0000800000000000000000000000000000000000000015e269e6a0f77f41dacb6f1ba481a17f5c5c00007ffffffffffffffffffffffffffffffffffffff05d3c681961fe531fdc9c30e1d59290201b8000007ffffffffffffffffffffffffffffffffffcb0950d4cef3a6ae8bafb84da824b4b9dc9be880739d78000000000000000000000000000000018503ee532a1fb82cb046b759c271670f788edfd8374d0007fffffffffffffffffffffffffffffae56d2cb73312915c87be595f4af62ff85a03a0a2cc5c0000080000000000000000000000000008e054ecad38c4a4384da0f491640fa287e0db9d1c1f1000000007fffffffffffffffffffffffff83f050a6e883a8c3a32bd2c02764137829f30cc3c4a00000000000800000000000000000000000423005dbb3dc3db8f28e1911ae7d9fe3733d0bb02240000000000000⟩
private theorem poly146 : (p146).test ⟨0,1,1,2⟩ 292 = true := by decide +kernel
private def c146 : Splits := [(321,[1237, 1244, 1258, 1286, 1341, 1396, 1424, 1438, 1445])]
private theorem oj146 : Curve.complete j146 381 p146 :=
  standalone (s := c146) (by decide +kernel)
private theorem gj146 : test .joint ⟨0,1,1,2⟩ j146 :=
  from_curve oj146 poly146 (by decide +kernel)
private def cf146 : Patch := ⟨132,372,2,[]⟩
private theorem of146 : Curve.complete f146 506 p146 :=
  transfer_sound (w := cf146) oj146 (by decide +kernel)
private theorem gf146 : test .full ⟨0,1,1,2⟩ f146 :=
  from_curve of146 poly146 (by decide +kernel)

theorem g146 : ∀ m, allowed m ⟨0,1,1,2⟩ → test m ⟨0,1,1,2⟩ (select m (Scalar.Kind.key ⟨0,1,1,2⟩))
  | .joint, _ => gj146
  | .full, _ => gf146
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p147 : Curve.Power := ⟨1229945007120768396323427424233989230837700231168000000,0x80000000000000000000000000000000000000000000000a7d66f8e7ab52a0cd85fdc11203a899007fffffffffffffffffffffffffffffffffffffffffff0f9dafff445c18460d6947c82d0f312a00008000000000000000000000000000000000000000068ba854587c55721e2b874536d5e07fc9740000800000000000000000000000000000000000000dc6729e63a839df206235330b4730dab55e8000007ffffffffffffffffffffffffffffffffffe1d52658628214af70f640386ae1919349894d802689d800000000000000000000000000000000c7ee4c7ea6347e4bd8cfe7d6c40b225a7d84f548126f0007fffffffffffffffffffffffffffffd6ef44c4707c5bd690b7eb01bd05abaa81e01358b9974000008000000000000000000000000000470999912de3c4305d981c51f1909762d4af3df095fb000000007fffffffffffffffffffffffffc182b89b067724ad676fe87ba2092852b8a6599696e000000000008000000000000000000000002296aab457e9b7a52cc1250345f347167bbf03e560c0000000000000⟩
private theorem poly147 : (p147).test ⟨0,1,1,3⟩ 292 = true := by decide +kernel
private def c147 : Splits := [(0,[590, 752, 833, 873, 893, 903, 908])]
private theorem oj147 : Curve.complete j147 383 p147 :=
  standalone (s := c147) (by decide +kernel)
private theorem gj147 : test .joint ⟨0,1,1,3⟩ j147 :=
  from_curve oj147 poly147 (by decide +kernel)
private def cf147 : Patch := ⟨144,379,2,[(524,[1301, 1308, 1321, 1347, 1400])]⟩
private theorem of147 : Curve.complete f147 525 p147 :=
  transfer_sound (w := cf147) oj147 (by decide +kernel)
private theorem gf147 : test .full ⟨0,1,1,3⟩ f147 :=
  from_curve of147 poly147 (by decide +kernel)

theorem g147 : ∀ m, allowed m ⟨0,1,1,3⟩ → test m ⟨0,1,1,3⟩ (select m (Scalar.Kind.key ⟨0,1,1,3⟩))
  | .joint, _ => gj147
  | .full, _ => gf147
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
