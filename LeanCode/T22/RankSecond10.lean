import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p322 : Curve.Power := ⟨307486251780192099080856856058497307709425057792000000,0x8000000000000000000000000000000000000000000000064ae3d8b455ba698241d14764713e2ae07fffffffffffffffffffffffffffffffffffffffffff68b8df456d2c47583e3b4031e51bd7ef14008000000000000000000000000000000000000000055d15e405d024d79111d756bc448842ebbe80007fffffffffffffffffffffffffffffffffffffed1ce338bf1d877782a69a8a699799da11d1d000007fffffffffffffffffffffffffffffffffffe533c1a7495629f3d0f6a2b22478804bc06c8a76e4798000000000000000000000000000000001d8081613639303b51cc73e5de413c6e4b2e8aef8ffbb007ffffffffffffffffffffffffffffff93eb09ad4e5cee51cbab20872154f6da63bcd62233cd0000080000000000000000000000000000bf69ed08a7c329286f31d2c45be47ad4e7bc54def91c00000007ffffffffffffffffffffffffff59f8d677002b8d28eac1b04bb67b0b15df52996b1e2000000000080000000000000000000000002abf27866d8633337e8d942a65af57f352be7ceb9f8000000000000⟩
private theorem poly322 : (p322).test ⟨0,2,4,2⟩ 292 = true := by decide +kernel
private def c322 : Splits := [(78,[337, 341, 349, 365, 396, 458])]
private theorem oj322 : Curve.complete j322 390 p322 :=
  standalone (s := c322) (by decide +kernel)
private theorem gj322 : test .joint ⟨0,2,4,2⟩ j322 :=
  from_curve oj322 poly322 (by decide +kernel)
private def cf322 : Patch := ⟨63,303,80,[(0,[518])]⟩
private theorem of322 : Curve.complete f322 368 p322 :=
  transfer_sound (w := cf322) oj322 (by decide +kernel)
private theorem gf322 : test .full ⟨0,2,4,2⟩ f322 :=
  from_curve of322 poly322 (by decide +kernel)

theorem g322 : ∀ m, allowed m ⟨0,2,4,2⟩ → test m ⟨0,2,4,2⟩ (select m (Scalar.Kind.key ⟨0,2,4,2⟩))
  | .joint, _ => gj322
  | .full, _ => gf322
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p323 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000f876571ab8fcecbd3234fb134cd98c8c33b80007fffffffffffffffffffffffffffffffffffffd594308701be4239184650794cc6cd8e35757000007fffffffffffffffffffffffffffffffffff1973cdc73e4cdb5a8fb00984cf6980e341459f64ad6b8000000000000000000000000000000008d3341edd4cb015fabef9bbc3d2fb54ae18ba0ceaff31007fffffffffffffffffffffffffffffe159d0b0f642674ad09b0cf526d85648f2b3682669b6700000800000000000000000000000000035a9bbebccfc584af9d4e8f000d70a07eb734fe9ceb5400000007fffffffffffffffffffffffffd1049e80dac09bc8d0cd4abae1e4eb7419df7cc415a600000000008000000000000000000000001168d5f9898163e74ca7e145fbe7edd59f83b76c2de8000000000000⟩
private theorem poly323 : (p323).test ⟨0,2,4,3⟩ 292 = true := by decide +kernel
private def c323 : Splits := [(22,[505, 614, 668, 695, 709, 716, 719, 721])]
private theorem oj323 : Curve.complete j323 380 p323 :=
  standalone (s := c323) (by decide +kernel)
private theorem gj323 : test .joint ⟨0,2,4,3⟩ j323 :=
  from_curve oj323 poly323 (by decide +kernel)
private def cf323 : Patch := ⟨104,354,24,[(459,[1105, 1132, 1185, 1292])]⟩
private theorem of323 : Curve.complete f323 460 p323 :=
  transfer_sound (w := cf323) oj323 (by decide +kernel)
private theorem gf323 : test .full ⟨0,2,4,3⟩ f323 :=
  from_curve of323 poly323 (by decide +kernel)

theorem g323 : ∀ m, allowed m ⟨0,2,4,3⟩ → test m ⟨0,2,4,3⟩ (select m (Scalar.Kind.key ⟨0,2,4,3⟩))
  | .joint, _ => gj323
  | .full, _ => gf323
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p324 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000ef7893745af2f10f311195e34cd98c8c33b80007fffffffffffffffffffffffffffffffffffffe3d1b763c623ee0ba898d1535cc6cd8e35757000007ffffffffffffffffffffffffffffffffffe834c5698a09738d9ac7c2af3316980e341459f64ad6b800000000000000000000000000000000c1e4ffb806ea720d6279dbc6df9bb54ae18ba0ceaff31007fffffffffffffffffffffffffffffd6f78f916dd361e64b0603d0f770be48f2b3682669b67000008000000000000000000000000000476f9b65fa8418de5ed07a5b30733d07eb734fe9ceb5400000007fffffffffffffffffffffffffc12a94cb65790d19f59644679192c4d419df7cc415a600000000008000000000000000000000001acdd489de799e34f19536c404befb2d9f83b76c2de8000000000000⟩
private theorem poly324 : (p324).test ⟨0,2,4,4⟩ 292 = true := by decide +kernel
private def c324 : Splits := [(0,[529, 658, 722, 754, 770, 778, 782, 784])]
private theorem oj324 : Curve.complete j324 386 p324 :=
  standalone (s := c324) (by decide +kernel)
private theorem gj324 : test .joint ⟨0,2,4,4⟩ j324 :=
  from_curve oj324 poly324 (by decide +kernel)
private def cf324 : Patch := ⟨125,382,2,[(0,[605, 634, 649, 656])]⟩
private theorem of324 : Curve.complete f324 510 p324 :=
  transfer_sound (w := cf324) oj324 (by decide +kernel)
private theorem gf324 : test .full ⟨0,2,4,4⟩ f324 :=
  from_curve of324 poly324 (by decide +kernel)

theorem g324 : ∀ m, allowed m ⟨0,2,4,4⟩ → test m ⟨0,2,4,4⟩ (select m (Scalar.Kind.key ⟨0,2,4,4⟩))
  | .joint, _ => gj324
  | .full, _ => gf324
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p325 : Curve.Power := ⟨307486251780192099080856856058497307709425057792000000,0x8000000000000000000000000000000000000000000000064ae3d8b455ba698241d14764713e2ae07fffffffffffffffffffffffffffffffffffffffffff68b8df456d2c47583e3b4031e51bd7ef1400800000000000000000000000000000000000000004cd39a99fef851cb0ffa103bc448842ebbe80007ffffffffffffffffffffffffffffffffffffffb5a6a158383334a12f91b64799799da11d1d000007fffffffffffffffffffffffffffffffffff4f0c4a78aba08772edc2c4208678804bc06c8a76e47980000000000000000000000000000000052323f2b6858a0e90856b3f080ad3c6e4b2e8aef8ffbb007fffffffffffffffffffffffffffffeedc6f7b4c76c9809725a8e442adb76da63bcd62233cd0000080000000000000000000000000001dbc7e4ab803f325ebeeae97755a7aad4e7bc54def91c00000007fffffffffffffffffffffffffe5c583b1fabb2a23b37514b16b158a115df52996b1e200000000008000000000000000000000000c10f108bbd09d80dcd62ec0af3202d7352be7ceb9f8000000000000⟩
private theorem poly325 : (p325).test ⟨0,2,4,5⟩ 292 = true := by decide +kernel
private def c325 : Splits := [(0,[547, 684, 752, 786]),(395,[1219, 1224, 1233, 1252, 1289, 1363])]
private theorem oj325 : Curve.complete j325 396 p325 :=
  standalone (s := c325) (by decide +kernel)
private theorem gj325 : test .joint ⟨0,2,4,5⟩ j325 :=
  from_curve oj325 poly325 (by decide +kernel)
private def cf325 : Patch := ⟨136,392,2,[(0,[619, 653, 670, 678, 682]),(531,[1218, 1219, 1221, 1226, 1235, 1253, 1289, 1361])]⟩
private theorem of325 : Curve.complete f325 532 p325 :=
  transfer_sound (w := cf325) oj325 (by decide +kernel)
private theorem gf325 : test .full ⟨0,2,4,5⟩ f325 :=
  from_curve of325 poly325 (by decide +kernel)

theorem g325 : ∀ m, allowed m ⟨0,2,4,5⟩ → test m ⟨0,2,4,5⟩ (select m (Scalar.Kind.key ⟨0,2,4,5⟩))
  | .joint, _ => gj325
  | .full, _ => gf325
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p326 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000dd7d0c279edef9b32ecacb834cd98c8c33b800080000000000000000000000000000000000000004cc51d4eef45b0c93dd3077cc6cd8e35757000007ffffffffffffffffffffffffffffffffffd56fd683b652bf3d7e6146dcff56980e341459f64ad6b8000000000000000000000000000000012b487b4c6b295368cf8e5bdc2473b54ae18ba0ceaff31007fffffffffffffffffffffffffffffc2330d525cf5571d3fdbf18898a18e48f2b3682669b670000080000000000000000000000000006afb5a5a55939a0528c79d318faba307eb734fe9ceb5400000007fffffffffffffffffffffffffa17681607ae9efbc3f2837c0f0ee779419df7cc415a600000000008000000000000000000000002d97d1aa886a12d03b6fe1c0166d15dd9f83b76c2de8000000000000⟩
private theorem poly326 : (p326).test ⟨0,2,4,6⟩ 292 = true := by decide +kernel
private def c326 : Splits := []
private theorem oj326 : Curve.complete j326 400 p326 :=
  standalone (s := c326) (by decide +kernel)
private theorem gj326 : test .joint ⟨0,2,4,6⟩ j326 :=
  from_curve oj326 poly326 (by decide +kernel)
private def cf326 : Patch := ⟨143,396,2,[]⟩
private theorem of326 : Curve.complete f326 544 p326 :=
  transfer_sound (w := cf326) oj326 (by decide +kernel)
private theorem gf326 : test .full ⟨0,2,4,6⟩ f326 :=
  from_curve of326 poly326 (by decide +kernel)

theorem g326 : ∀ m, allowed m ⟨0,2,4,6⟩ → test m ⟨0,2,4,6⟩ (select m (Scalar.Kind.key ⟨0,2,4,6⟩))
  | .joint, _ => gj326
  | .full, _ => gf326
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p336 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000001118d15029c38ef731db67ffb4cd98c8c33b80007fffffffffffffffffffffffffffffffffffffad42c4d91196ae47ea64186a4cc6cd8e3575700000800000000000000000000000000000000000c973516a2412ccbea0b12158356980e341459f64ad6b7fffffffffffffffffffffffffffffffff31d011507394514a36863a4c6e3b54ae18ba0ceaff3100800000000000000000000000000000001b7a78a906e0f4264fb687be022648f2b3682669b6700000800000000000000000000000000000f1448264a28000207fa08a3f2e9b07eb734fe9ceb54000000080000000000000000000000000004b4c2c0116efc7a4cd5d9fc7f926d419df7cc415a600000000007ffffffffffffffffffffffff1300b00491f0711029cd86299f5ce559f83b76c2de8000000000000⟩
private theorem poly336 : (p336).test ⟨0,2,5,0⟩ 292 = true := by decide +kernel
private def c336 : Splits := [(690,[704, 718, 746, 803, 916])]
private theorem oj336 : Curve.complete j336 691 p336 :=
  standalone (s := c336) (by decide +kernel)
private theorem gj336 : test .joint ⟨0,2,5,0⟩ j336 :=
  from_curve oj336 poly336 (by decide +kernel)
private theorem of336 : Curve.complete f336 691 p336 :=
  oj336
private theorem gf336 : test .full ⟨0,2,5,0⟩ f336 :=
  from_curve of336 poly336 (by decide +kernel)

theorem g336 : ∀ m, allowed m ⟨0,2,5,0⟩ → test m ⟨0,2,5,0⟩ (select m (Scalar.Kind.key ⟨0,2,5,0⟩))
  | .joint, _ => gj336
  | .full, _ => gf336
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p337 : Curve.Power := ⟨307486251780192099080856856058497307709425057792000000,0x8000000000000000000000000000000000000000000000064ae3d8b455ba698241d14764713e2ae07fffffffffffffffffffffffffffffffffffffffffff68b8df456d2c47583e3b4031e51bd7ef140080000000000000000000000000000000000000000582fc5c96a0fa69709865e43c448842ebbe80007fffffffffffffffffffffffffffffffffffffe92ac3e747541e08d3923316c99799da11d1d00000800000000000000000000000000000000000111948be821f0e14947f16423278804bc06c8a76e4798000000000000000000000000000000000d44ea4a6872e740c8a6368fcdc53c6e4b2e8aef8ffbb007ffffffffffffffffffffffffffffffc93131db587f3da8ae8e47684de2f6da63bcd62233cd000008000000000000000000000000000063d0bfedb636adbd72910a724ee44ad4e7bc54def91c00000007ffffffffffffffffffffffffffad06b7cd945205d9887726ed28d00115df52996b1e200000000007ffffffffffffffffffffffffe31addadf5d15ca37d8b9f58b999e8f352be7ceb9f8000000000000⟩
private theorem poly337 : (p337).test ⟨0,2,5,1⟩ 292 = true := by decide +kernel
private def c337 : Splits := [(424,[654, 656, 659, 665, 678, 704, 755, 857, 1061])]
private theorem oj337 : Curve.complete j337 425 p337 :=
  standalone (s := c337) (by decide +kernel)
private theorem gj337 : test .joint ⟨0,2,5,1⟩ j337 :=
  from_curve oj337 poly337 (by decide +kernel)
private def cf337 : Patch := ⟨1,191,234,[]⟩
private theorem of337 : Curve.complete f337 192 p337 :=
  transfer_sound (w := cf337) oj337 (by decide +kernel)
private theorem gf337 : test .full ⟨0,2,5,1⟩ f337 :=
  from_curve of337 poly337 (by decide +kernel)

theorem g337 : ∀ m, allowed m ⟨0,2,5,1⟩ → test m ⟨0,2,5,1⟩ (select m (Scalar.Kind.key ⟨0,2,5,1⟩))
  | .joint, _ => gj337
  | .full, _ => gf337
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p338 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000ff918db5e024f8171b6fb59b4cd98c8c33b80007fffffffffffffffffffffffffffffffffffffc9bdd2929a6205ed0b091a1e6cc6cd8e35757000007fffffffffffffffffffffffffffffffffff9d24630ce8a787bcda496434f96980e341459f64ad6b8000000000000000000000000000000005c807ca96b782670107ce3ba0bbbb54ae18ba0ceaff31007fffffffffffffffffffffffffffffeb56f8399828d62b1b25a43f5f32f648f2b3682669b67000008000000000000000000000000000247d0376bfb20126ea76c3609e670107eb734fe9ceb5400000007fffffffffffffffffffffffffe09738c11687d269ee5f50f92754d99419df7cc415a6000000000080000000000000000000000003fa0820f30f7bac4c77835eaba3e9059f83b76c2de8000000000000⟩
private theorem poly338 : (p338).test ⟨0,2,5,2⟩ 292 = true := by decide +kernel
private def c338 : Splits := [(524,[782, 785, 791, 802, 825, 871, 962, 1145])]
private theorem oj338 : Curve.complete j338 525 p338 :=
  standalone (s := c338) (by decide +kernel)
private theorem gj338 : test .joint ⟨0,2,5,2⟩ j338 :=
  from_curve oj338 poly338 (by decide +kernel)
private def cf338 : Patch := ⟨1,264,259,[]⟩
private theorem of338 : Curve.complete f338 269 p338 :=
  transfer_sound (w := cf338) oj338 (by decide +kernel)
private theorem gf338 : test .full ⟨0,2,5,2⟩ f338 :=
  from_curve of338 poly338 (by decide +kernel)

theorem g338 : ∀ m, allowed m ⟨0,2,5,2⟩ → test m ⟨0,2,5,2⟩ (select m (Scalar.Kind.key ⟨0,2,5,2⟩))
  | .joint, _ => gj338
  | .full, _ => gf338
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
