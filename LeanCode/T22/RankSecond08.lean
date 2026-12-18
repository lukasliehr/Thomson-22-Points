import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p288 : Curve.Power := ⟨16472477773938862450760188717419498627290628096000000,0x8000000000000000000000000000000000000000000000003cdb2216fc67c99bec37453b0cc374487ffffffffffffffffffffffffffffffffffffffffffffa8d841b7ec9d557500fff70f1236787e9008000000000000000000000000000000000000000003215032a76141f5e50b41bdd3937c5fede80007fffffffffffffffffffffffffffffffffffffff17b540a05d8746adccb3b0967e8bb7f7d02800008000000000000000000000000000000000000226d4dec0f3df3ae4bb953ae9074ec0d066c43d55477ffffffffffffffffffffffffffffffffffdc1ce0c78e4cc9c957b5c1452e9e82f6c3ecab66e782080000000000000000000000000000000009397edbb2b695971ad370765460e3758ae0e35db8c00008000000000000000000000000000000070e24131e90b12bd3f2d282ca18d6c1f5fbfc558f80000008000000000000000000000000000037c0a4a2064e1d5d97ad8fdd54104b3b5dfad2d8c80000000007fffffffffffffffffffffffffe80cb16126a76de6638b171f55129bd7d61128d768000000000000⟩
private theorem poly288 : (p288).test ⟨0,2,2,0⟩ 292 = true := by decide +kernel
private def c288 : Splits := [(60,[66, 73, 87, 115, 170])]
private theorem oj288 : Curve.complete j288 421 p288 :=
  standalone (s := c288) (by decide +kernel)
private theorem gj288 : test .joint ⟨0,2,2,0⟩ j288 :=
  from_curve oj288 poly288 (by decide +kernel)
private theorem of288 : Curve.complete f288 421 p288 :=
  oj288
private theorem gf288 : test .full ⟨0,2,2,0⟩ f288 :=
  from_curve of288 poly288 (by decide +kernel)

theorem g288 : ∀ m, allowed m ⟨0,2,2,0⟩ → test m ⟨0,2,2,0⟩ (select m (Scalar.Kind.key ⟨0,2,2,0⟩))
  | .joint, _ => gj288
  | .full, _ => gf288
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p289 : Curve.Power := ⟨16472477773938862450760188717419498627290628096000000,0x8000000000000000000000000000000000000000000000003cdb2216fc67c99bec37453b0cc374487ffffffffffffffffffffffffffffffffffffffffffffa8d841b7ec9d557500fff70f1236787e9008000000000000000000000000000000000000000002f835d8d36a38e512bce913d3937c5fede80007fffffffffffffffffffffffffffffffffffffff58ce849196337cb9850846c47e8bb7f7d02800007fffffffffffffffffffffffffffffffffffff7869995990a0e64e63ccaf2ac74ec0d066c43d554780000000000000000000000000000000000cd004463e125a8512c76e608151e82f6c3ecab66e78207fffffffffffffffffffffffffffffffd11b92cb4b79078dea719f868c910e3758ae0e35db8c000080000000000000000000000000000051b04d944b310db48ae1c5ed98902d6c1f5fbfc558f80000007fffffffffffffffffffffffffffbb05027a5166e7db13ed0537d3c978b3b5dfad2d8c80000000008000000000000000000000000012fef3f4f43ac1927a11303aeb32d8d7d61128d768000000000000⟩
private theorem poly289 : (p289).test ⟨0,2,2,1⟩ 292 = true := by decide +kernel
private def c289 : Splits := [(75,[484, 574, 619, 641, 652, 658, 661, 662, 663])]
private theorem oj289 : Curve.complete j289 298 p289 :=
  standalone (s := c289) (by decide +kernel)
private theorem gj289 : test .joint ⟨0,2,2,1⟩ j289 :=
  from_curve oj289 poly289 (by decide +kernel)
private def cf289 : Patch := ⟨59,221,77,[(0,[534, 570, 588, 597, 602])]⟩
private theorem of289 : Curve.complete f289 280 p289 :=
  transfer_sound (w := cf289) oj289 (by decide +kernel)
private theorem gf289 : test .full ⟨0,2,2,1⟩ f289 :=
  from_curve of289 poly289 (by decide +kernel)

theorem g289 : ∀ m, allowed m ⟨0,2,2,1⟩ → test m ⟨0,2,2,1⟩ (select m (Scalar.Kind.key ⟨0,2,2,1⟩))
  | .joint, _ => gj289
  | .full, _ => gf289
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p290 : Curve.Power := ⟨5490825924646287483586729572473166209096876032000000,0x80000000000000000000000000000000000000000000000014490b5cfecd4333f967c1be59967c187ffffffffffffffffffffffffffffffffffffffffffffe2f2c092a43471d1aafffd050612282a3008000000000000000000000000000000000000000000efb3d4ffd10ff16acf85789bdbd41ff9f80007fffffffffffffffffffffffffffffffffffffffddf7ed80ef9fe641bf1ef450d4d93d529ab800007ffffffffffffffffffffffffffffffffffffeedff7150b9cb85e8040161242d1a40457796bf1c6d8000000000000000000000000000000000094a138001154d79dab12ae43a934d652414ee3ccf7d607fffffffffffffffffffffffffffffffe08bd9e2f3ece1eb76675801e69eaf67c83a04bc9e840000800000000000000000000000000000364fe84d217db01cc82c1f91017f99ceb51fea971da80000007fffffffffffffffffffffffffffd0d9fe38d622f9f56f75107b461b4ee691f539b9d980000000008000000000000000000000000014a5bcd8409a0714dadd18722b1bb1f29cb062f278000000000000⟩
private theorem poly290 : (p290).test ⟨0,2,2,2⟩ 292 = true := by decide +kernel
private def c290 : Splits := [(4,[549, 693, 765, 801, 819, 828, 833, 835])]
private theorem oj290 : Curve.complete j290 364 p290 :=
  standalone (s := c290) (by decide +kernel)
private theorem gj290 : test .joint ⟨0,2,2,2⟩ j290 :=
  from_curve oj290 poly290 (by decide +kernel)
private def cf290 : Patch := ⟨122,351,6,[]⟩
private theorem of290 : Curve.complete f290 475 p290 :=
  transfer_sound (w := cf290) oj290 (by decide +kernel)
private theorem gf290 : test .full ⟨0,2,2,2⟩ f290 :=
  from_curve of290 poly290 (by decide +kernel)

theorem g290 : ∀ m, allowed m ⟨0,2,2,2⟩ → test m ⟨0,2,2,2⟩ (select m (Scalar.Kind.key ⟨0,2,2,2⟩))
  | .joint, _ => gj290
  | .full, _ => gf290
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p291 : Curve.Power := ⟨16472477773938862450760188717419498627290628096000000,0x8000000000000000000000000000000000000000000000003cdb2216fc67c99bec37453b0cc374487ffffffffffffffffffffffffffffffffffffffffffffa8d841b7ec9d557500fff70f1236787e9008000000000000000000000000000000000000000002a601252b7c26c36e2037bfd3937c5fede80007fffffffffffffffffffffffffffffffffffffffdb010c74078be8d0f5b173207e8bb7f7d02800007ffffffffffffffffffffffffffffffffffffa1b930e8aca243d21b43b97ae474ec0d066c43d554780000000000000000000000000000000002aec70b9c86d76560d5f92f8de21e82f6c3ecab66e78207fffffffffffffffffffffffffffffff722b88866c1443f6dbfa7084db270e3758ae0e35db8c0000800000000000000000000000000000f42f243a7dc112f82626f778706d6d6c1f5fbfc558f80000007fffffffffffffffffffffffffff2a16f2dab36af3e588d15dabd0da60b3b5dfad2d8c80000000008000000000000000000000000068e3791c8f6168eaa71d6272177352d7d61128d768000000000000⟩
private theorem poly291 : (p291).test ⟨0,2,2,3⟩ 292 = true := by decide +kernel
private def c291 : Splits := [(379,[1347, 1395, 1419, 1431, 1437, 1440])]
private theorem oj291 : Curve.complete j291 447 p291 :=
  standalone (s := c291) (by decide +kernel)
private theorem gj291 : test .joint ⟨0,2,2,3⟩ j291 :=
  from_curve oj291 poly291 (by decide +kernel)
private def cf291 : Patch := ⟨139,438,2,[]⟩
private theorem of291 : Curve.complete f291 579 p291 :=
  transfer_sound (w := cf291) oj291 (by decide +kernel)
private theorem gf291 : test .full ⟨0,2,2,3⟩ f291 :=
  from_curve of291 poly291 (by decide +kernel)

theorem g291 : ∀ m, allowed m ⟨0,2,2,3⟩ → test m ⟨0,2,2,3⟩ (select m (Scalar.Kind.key ⟨0,2,2,3⟩))
  | .joint, _ => gj291
  | .full, _ => gf291
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p292 : Curve.Power := ⟨16472477773938862450760188717419498627290628096000000,0x8000000000000000000000000000000000000000000000003cdb2216fc67c99bec37453b0cc374487ffffffffffffffffffffffffffffffffffffffffffffa8d841b7ec9d557500fff70f1236787e90080000000000000000000000000000000000000000027ce6cb57851db29bd1df15d3937c5fede800080000000000000000000000000000000000000001c1a506540381edcae06094e7e8bb7f7d02800007ffffffffffffffffffffffffffffffffffff76d27c92366e5e88b5c730bf0074ec0d066c43d5547800000000000000000000000000000000039faa6f38d9b043e8aaba5450c89e82f6c3ecab66e78207fffffffffffffffffffffffffffffff42b38363fc61e22b54bed90402720e3758ae0e35db8c0000800000000000000000000000000001456e8f8d97091599f3c9903ddc5c0d6c1f5fbfc558f80000007ffffffffffffffffffffffffffee19feb0ae46cf9eac34389e5cf62d4b3b5dfad2d8c80000000008000000000000000000000000093d5bbb05cf4bc96bda37b8dad938fd7d61128d768000000000000⟩
private theorem poly292 : (p292).test ⟨0,2,2,4⟩ 292 = true := by decide +kernel
private def c292 : Splits := [(0,[579, 733, 810, 848, 867, 877, 882]),(420,[1307, 1308, 1311, 1316, 1327, 1349, 1393, 1437, 1459, 1470, 1475, 1478, 1479, 1480])]
private theorem oj292 : Curve.complete j292 451 p292 :=
  standalone (s := c292) (by decide +kernel)
private theorem gj292 : test .joint ⟨0,2,2,4⟩ j292 :=
  from_curve oj292 poly292 (by decide +kernel)
private def cf292 : Patch := ⟨147,442,2,[]⟩
private theorem of292 : Curve.complete f292 591 p292 :=
  transfer_sound (w := cf292) oj292 (by decide +kernel)
private theorem gf292 : test .full ⟨0,2,2,4⟩ f292 :=
  from_curve of292 poly292 (by decide +kernel)

theorem g292 : ∀ m, allowed m ⟨0,2,2,4⟩ → test m ⟨0,2,2,4⟩ (select m (Scalar.Kind.key ⟨0,2,2,4⟩))
  | .joint, _ => gj292
  | .full, _ => gf292
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p293 : Curve.Power := ⟨5490825924646287483586729572473166209096876032000000,0x80000000000000000000000000000000000000000000000014490b5cfecd4333f967c1be59967c187ffffffffffffffffffffffffffffffffffffffffffffe2f2c092a43471d1aafffd050612282a3008000000000000000000000000000000000000000000c6997b2bda06e098812cce9bdbd41ff9f800080000000000000000000000000000000000000001f113172284c1c4d77738a7ed4d93d529ab800007ffffffffffffffffffffffffffffffffffffc3f942be9568d3151ac38d565ed1a40457796bf1c6d8000000000000000000000000000000000185849b9c642db6257fd3d3068fb4d652414ee3ccf7d607fffffffffffffffffffffffffffffffb113d4c0843a801fef2bc0810de9af67c83a04bc9e840000800000000000000000000000000000878f53a03ac5b2be95ceb8566d6e39ceb51fea971da80000007fffffffffffffffffffffffffff8862f6690724fffaa9e73cb544a3c2e691f539b9d98000000000800000000000000000000000003f97ff6c0e2d5ac0f163318dc13beef29cb062f278000000000000⟩
private theorem poly293 : (p293).test ⟨0,2,2,5⟩ 292 = true := by decide +kernel
private def c293 : Splits := []
private theorem oj293 : Curve.complete j293 412 p293 :=
  standalone (s := c293) (by decide +kernel)
private theorem gj293 : test .joint ⟨0,2,2,5⟩ j293 :=
  from_curve oj293 poly293 (by decide +kernel)
private def cf293 : Patch := ⟨150,408,2,[(0,[649, 697, 721, 733, 739, 742, 744]),(560,[1308, 1311, 1317, 1330, 1355, 1405])]⟩
private theorem of293 : Curve.complete f293 561 p293 :=
  transfer_sound (w := cf293) oj293 (by decide +kernel)
private theorem gf293 : test .full ⟨0,2,2,5⟩ f293 :=
  from_curve of293 poly293 (by decide +kernel)

theorem g293 : ∀ m, allowed m ⟨0,2,2,5⟩ → test m ⟨0,2,2,5⟩ (select m (Scalar.Kind.key ⟨0,2,2,5⟩))
  | .joint, _ => gj293
  | .full, _ => gf293
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p294 : Curve.Power := ⟨16472477773938862450760188717419498627290628096000000,0x8000000000000000000000000000000000000000000000003cdb2216fc67c99bec37453b0cc374487ffffffffffffffffffffffffffffffffffffffffffffa8d841b7ec9d557500fff70f1236787e90080000000000000000000000000000000000000000022ab217af970b90f7352dc1d3937c5fede800080000000000000000000000000000000000000009e4cd847b1908af41eaf35aa7e8bb7f7d02800007ffffffffffffffffffffffffffffffffffff210513e54a0693f5eace1f473874ec0d066c43d554780000000000000000000000000000000005817136717f6200f8543c9dd6959e82f6c3ecab66e78207ffffffffffffffffffffffffffffffee3c3791f1cfd1e944647aa0251080e3758ae0e35db8c0000800000000000000000000000000001e7ed6633c9991add8f0ec1c8b4394d6c1f5fbfc558f80000007ffffffffffffffffffffffffffe50b1db6b467105f53827e259cc73bcb3b5dfad2d8c800000000080000000000000000000000000e9ba40d7f81b63eeeaafadc4d9d409d7d61128d768000000000000⟩
private theorem poly294 : (p294).test ⟨0,2,2,6⟩ 292 = true := by decide +kernel
private def c294 : Splits := [(404,[1307, 1314, 1327, 1353, 1406])]
private theorem oj294 : Curve.complete j294 405 p294 :=
  standalone (s := c294) (by decide +kernel)
private theorem gj294 : test .joint ⟨0,2,2,6⟩ j294 :=
  from_curve oj294 poly294 (by decide +kernel)
private def cf294 : Patch := ⟨153,401,2,[]⟩
private theorem of294 : Curve.complete f294 559 p294 :=
  transfer_sound (w := cf294) oj294 (by decide +kernel)
private theorem gf294 : test .full ⟨0,2,2,6⟩ f294 :=
  from_curve of294 poly294 (by decide +kernel)

theorem g294 : ∀ m, allowed m ⟨0,2,2,6⟩ → test m ⟨0,2,2,6⟩ (select m (Scalar.Kind.key ⟨0,2,2,6⟩))
  | .joint, _ => gj294
  | .full, _ => gf294
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p304 : Curve.Power := ⟨307486251780192099080856856058497307709425057792000000,0x8000000000000000000000000000000000000000000000064ae3d8b455ba698241d14764713e2ae07fffffffffffffffffffffffffffffffffffffffffff68b8df456d2c47583e3b4031e51bd7ef1400800000000000000000000000000000000000000005c70ba5dadfef00919d7f1c3c448842ebbe80007fffffffffffffffffffffffffffffffffffffe2d17bad72814513a1688123f99799da11d1d000008000000000000000000000000000000000004f75b1beae42e853f0a20db3b478804bc06c8a76e4797fffffffffffffffffffffffffffffffff90a5aadd1e00888246871314c513c6e4b2e8aef8ffbb00800000000000000000000000000000004c8f377cb2af54342188be8eb4076da63bcd62233cd000007fffffffffffffffffffffffffffffea52280c0d39b5d1c1984636f217ad4e7bc54def91c0000000800000000000000000000000000048b9077c07dff66007c9edf49487f15df52996b1e200000000007ffffffffffffffffffffffffdc13885995b764e930ba311b8453f17352be7ceb9f8000000000000⟩
private theorem poly304 : (p304).test ⟨0,2,3,0⟩ 292 = true := by decide +kernel
private def c304 : Splits := [(0,[31]),(43,[107, 110, 115, 125, 146, 188])]
private theorem oj304 : Curve.complete j304 437 p304 :=
  standalone (s := c304) (by decide +kernel)
private theorem gj304 : test .joint ⟨0,2,3,0⟩ j304 :=
  from_curve oj304 poly304 (by decide +kernel)
private theorem of304 : Curve.complete f304 437 p304 :=
  oj304
private theorem gf304 : test .full ⟨0,2,3,0⟩ f304 :=
  from_curve of304 poly304 (by decide +kernel)

theorem g304 : ∀ m, allowed m ⟨0,2,3,0⟩ → test m ⟨0,2,3,0⟩ (select m (Scalar.Kind.key ⟨0,2,3,0⟩))
  | .joint, _ => gj304
  | .full, _ => gf304
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
