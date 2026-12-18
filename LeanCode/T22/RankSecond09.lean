import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p305 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c00800000000000000000000000000000000000000010c546b72abf2d46d4c64701b4cd98c8c33b80007fffffffffffffffffffffffffffffffffffffb6b1f9e51be97b0d748c0445fcc6cd8e357570000080000000000000000000000000000000000058399e0d6d13167aeeb24a897f6980e341459f64ad6b8000000000000000000000000000000001fd0cdd3a7bf8a4623c3939e875fb54ae18ba0ceaff31007ffffffffffffffffffffffffffffff6836c86eda9089816cf91177cb47e48f2b3682669b670000080000000000000000000000000001184d5f251af6db4da405a3dd4727a07eb734fe9ceb5400000007ffffffffffffffffffffffffff1002160fed0113444e057768d6b713419df7cc415a6000000000080000000000000000000000002a8a821210a9d395e103eb331a6ca9d9f83b76c2de8000000000000⟩
private theorem poly305 : (p305).test ⟨0,2,3,1⟩ 292 = true := by decide +kernel
private def c305 : Splits := [(116,[384, 424, 463, 483]),(349,[740, 746, 757, 780, 826, 918, 1102])]
private theorem oj305 : Curve.complete j305 350 p305 :=
  standalone (s := c305) (by decide +kernel)
private theorem gj305 : test .joint ⟨0,2,3,1⟩ j305 :=
  from_curve oj305 poly305 (by decide +kernel)
private def cf305 : Patch := ⟨38,232,118,[]⟩
private theorem of305 : Curve.complete f305 270 p305 :=
  transfer_sound (w := cf305) oj305 (by decide +kernel)
private theorem gf305 : test .full ⟨0,2,3,1⟩ f305 :=
  from_curve of305 poly305 (by decide +kernel)

theorem g305 : ∀ m, allowed m ⟨0,2,3,1⟩ → test m ⟨0,2,3,1⟩ (select m (Scalar.Kind.key ⟨0,2,3,1⟩))
  | .joint, _ => gj305
  | .full, _ => gf305
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p306 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c00800000000000000000000000000000000000000010356a7cc4de8d8bf4b410aeb4cd98c8c33b80007fffffffffffffffffffffffffffffffffffffc4ef80c1e04f26e004de85200cc6cd8e35757000007fffffffffffffffffffffffffffffffffffc21226decf5d73fa0b7e6bf7e16980e341459f64ad6b80000000000000000000000000000000054828b9dd9defaf3da4dd3a929cbb54ae18ba0ceaff31007fffffffffffffffffffffffffffffec212b67653a0333913a87f34d4ce648f2b3682669b67000008000000000000000000000000000234ab56c7f372e483f3beba9040ead07eb734fe9ceb5400000007fffffffffffffffffffffffffe12617ab8988828569a951233d194a9419df7cc415a600000000008000000000000000000000000c0da6b17602d78702fd94313a7dd7f59f83b76c2de8000000000000⟩
private theorem poly306 : (p306).test ⟨0,2,3,2⟩ 292 = true := by decide +kernel
private def c306 : Splits := [(17,[276, 280, 287, 302, 332, 391, 510])]
private theorem oj306 : Curve.complete j306 370 p306 :=
  standalone (s := c306) (by decide +kernel)
private theorem gj306 : test .joint ⟨0,2,3,2⟩ j306 :=
  from_curve oj306 poly306 (by decide +kernel)
private def cf306 : Patch := ⟨107,344,19,[(0,[578, 610, 626, 634, 638, 640])]⟩
private theorem of306 : Curve.complete f306 453 p306 :=
  transfer_sound (w := cf306) oj306 (by decide +kernel)
private theorem gf306 : test .full ⟨0,2,3,2⟩ f306 :=
  from_curve of306 poly306 (by decide +kernel)

theorem g306 : ∀ m, allowed m ⟨0,2,3,2⟩ → test m ⟨0,2,3,2⟩ (select m (Scalar.Kind.key ⟨0,2,3,2⟩))
  | .joint, _ => gj306
  | .full, _ => gf306
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p307 : Curve.Power := ⟨307486251780192099080856856058497307709425057792000000,0x8000000000000000000000000000000000000000000000064ae3d8b455ba698241d14764713e2ae07fffffffffffffffffffffffffffffffffffffffffff68b8df456d2c47583e3b4031e51bd7ef1400800000000000000000000000000000000000000005372f6b74ff4f45b18b48c93c448842ebbe80007ffffffffffffffffffffffffffffffffffffff10f028a36e6f0e631bb01fe099799da11d1d000007fffffffffffffffffffffffffffffffffffb94e3a90108d45d30d6e2f221678804bc06c8a76e4798000000000000000000000000000000002dbc187803ff7935daf2b13beebd3c6e4b2e8aef8ffbb007ffffffffffffffffffffffffffffff5ea4e17f443a9efae8c7f9a5f4c6f6da63bcd62233cd00000800000000000000000000000000011b031a23994fa4936bd29b1668e4aad4e7bc54def91c00000007ffffffffffffffffffffffffff06eaf5206c0514784d0c39aa44261515df52996b1e2000000000080000000000000000000000007263715ee53b09c37f8f88fc11c4c6f352be7ceb9f8000000000000⟩
private theorem poly307 : (p307).test ⟨0,2,3,3⟩ 292 = true := by decide +kernel
private def c307 : Splits := []
private theorem oj307 : Curve.complete j307 413 p307 :=
  standalone (s := c307) (by decide +kernel)
private theorem gj307 : test .joint ⟨0,2,3,3⟩ j307 :=
  from_curve oj307 poly307 (by decide +kernel)
private def cf307 : Patch := ⟨135,404,2,[(0,[613, 652, 671, 681])]⟩
private theorem of307 : Curve.complete f307 541 p307 :=
  transfer_sound (w := cf307) oj307 (by decide +kernel)
private theorem gf307 : test .full ⟨0,2,3,3⟩ f307 :=
  from_curve of307 poly307 (by decide +kernel)

theorem g307 : ∀ m, allowed m ⟨0,2,3,3⟩ → test m ⟨0,2,3,3⟩ (select m (Scalar.Kind.key ⟨0,2,3,3⟩))
  | .joint, _ => gj307
  | .full, _ => gf307
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p308 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000f15b207f91d4e16348fa408b4cd98c8c33b80007fffffffffffffffffffffffffffffffffffffe16a8e7b691a7e85258386d42cc6cd8e35757000007ffffffffffffffffffffffffffffffffffe95c3388193f22ef84516aed4a56980e341459f64ad6b800000000000000000000000000000000bde607323e1ddc4f476253be6ea3b54ae18ba0ceaff31007fffffffffffffffffffffffffffffd75ca928545bf86a861075aaee7db648f2b3682669b6700000800000000000000000000000000046d67460da46af6f09330e7f63471307eb734fe9ceb5400000007fffffffffffffffffffffffffc17204409ef96527b33b447c9c74fd5419df7cc415a600000000008000000000000000000000001ed7a3d21ff34c224cd83f2d4c2bf2a59f83b76c2de8000000000000⟩
private theorem poly308 : (p308).test ⟨0,2,3,4⟩ 292 = true := by decide +kernel
private def c308 : Splits := [(0,[563, 709, 782, 818, 836, 845, 850, 852]),(403,[1264, 1271, 1286, 1315, 1374])]
private theorem oj308 : Curve.complete j308 423 p308 :=
  standalone (s := c308) (by decide +kernel)
private theorem gj308 : test .joint ⟨0,2,3,4⟩ j308 :=
  from_curve oj308 poly308 (by decide +kernel)
private def cf308 : Patch := ⟨146,414,2,[]⟩
private theorem of308 : Curve.complete f308 562 p308 :=
  transfer_sound (w := cf308) oj308 (by decide +kernel)
private theorem gf308 : test .full ⟨0,2,3,4⟩ f308 :=
  from_curve of308 poly308 (by decide +kernel)

theorem g308 : ∀ m, allowed m ⟨0,2,3,4⟩ → test m ⟨0,2,3,4⟩ (select m (Scalar.Kind.key ⟨0,2,3,4⟩))
  | .joint, _ => gj308
  | .full, _ => gf308
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p309 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000e85d5cd933cae5b547d6db5b4cd98c8c33b80007fffffffffffffffffffffffffffffffffffffefa815582d802a57b5d607ae3cc6cd8e35757000007ffffffffffffffffffffffffffffffffffdff9bc152f63c8c7761e2d043076980e341459f64ad6b800000000000000000000000000000000f297c4fc703d4cfcfdec93c9110fb54ae18ba0ceaff31007fffffffffffffffffffffffffffffccfa6808cbecf306007b6c86bf161e48f2b3682669b67000008000000000000000000000000000589c53db07ce70026e2e9fea92e34607eb734fe9ceb5400000007fffffffffffffffffffffffffb197fa8b29b1d678d8043e294c22d6b419df7cc415a60000000000800000000000000000000000283ca26274eb866ff1c594ab5502fffd9f83b76c2de8000000000000⟩
private theorem poly309 : (p309).test ⟨0,2,3,5⟩ 292 = true := by decide +kernel
private def c309 : Splits := [(407,[1277, 1279, 1283, 1290, 1305, 1334, 1393])]
private theorem oj309 : Curve.complete j309 408 p309 :=
  standalone (s := c309) (by decide +kernel)
private theorem gj309 : test .joint ⟨0,2,3,5⟩ j309 :=
  from_curve oj309 poly309 (by decide +kernel)
private def cf309 : Patch := ⟨150,404,2,[]⟩
private theorem of309 : Curve.complete f309 558 p309 :=
  transfer_sound (w := cf309) oj309 (by decide +kernel)
private theorem gf309 : test .full ⟨0,2,3,5⟩ f309 :=
  from_curve of309 poly309 (by decide +kernel)

theorem g309 : ∀ m, allowed m ⟨0,2,3,5⟩ → test m ⟨0,2,3,5⟩ (select m (Scalar.Kind.key ⟨0,2,3,5⟩))
  | .joint, _ => gj309
  | .full, _ => gf309
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p310 : Curve.Power := ⟨307486251780192099080856856058497307709425057792000000,0x8000000000000000000000000000000000000000000000064ae3d8b455ba698241d14764713e2ae07fffffffffffffffffffffffffffffffffffffffffff68b8df456d2c47583e3b4031e51bd7ef1400800000000000000000000000000000000000000004a753310f1eaf8ad17912763c448842ebbe80007fffffffffffffffffffffffffffffffffffffff4c8966fb4c9cb8c20d82d8199799da11d1d000007fffffffffffffffffffffffffffffffffff2326c36172d7a3522a3a50907878804bc06c8a76e479800000000000000000000000000000000626dd642361ee9e3917cf14691293c6e4b2e8aef8ffbb007fffffffffffffffffffffffffffffeb880cf86bd4a48b28f776762fe4d76da63bcd62233cd0000080000000000000000000000000002376111c671cbadc9bb8bb1c962a7dad4e7bc54def91c00000007fffffffffffffffffffffffffe094a59c9178c298a999bd4753f03ab15df52996b1e20000000000800000000000000000000000108b35a6434beae9dce64e0dc9f359c7352be7ceb9f8000000000000⟩
private theorem poly310 : (p310).test ⟨0,2,3,6⟩ 292 = true := by decide +kernel
private def c310 : Splits := [(0,[578, 729, 804, 842, 861, 870, 875, 877, 878]),(404,[1290, 1297, 1311, 1340, 1397])]
private theorem oj310 : Curve.complete j310 405 p310 :=
  standalone (s := c310) (by decide +kernel)
private theorem gj310 : test .joint ⟨0,2,3,6⟩ j310 :=
  from_curve oj310 poly310 (by decide +kernel)
private def cf310 : Patch := ⟨154,401,2,[]⟩
private theorem of310 : Curve.complete f310 560 p310 :=
  transfer_sound (w := cf310) oj310 (by decide +kernel)
private theorem gf310 : test .full ⟨0,2,3,6⟩ f310 :=
  from_curve of310 poly310 (by decide +kernel)

theorem g310 : ∀ m, allowed m ⟨0,2,3,6⟩ → test m ⟨0,2,3,6⟩ (select m (Scalar.Kind.key ⟨0,2,3,6⟩))
  | .joint, _ => gj310
  | .full, _ => gf310
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p320 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000001136fa20dd31adfc7359f2aa34cd98c8c33b80007fffffffffffffffffffffffffffffffffffffaadb9bf0b48d3ec1674ecdeb1cc6cd8e3575700000800000000000000000000000000000000000dbea3353176dc2dd394ba539a96980e341459f64ad6b7ffffffffffffffffffffffffffffffffef1e088f3e6caf568850db9c55ebb54ae18ba0ceaff31008000000000000000000000000000000080940f8f8f7778615a2861b50f1e48f2b3682669b6700000800000000000000000000000000000581d7d44651690cae234ae72027107eb734fe9ceb540000000800000000000000000000000000092bba13a9747d562725db4d2db5f5419df7cc415a600000000007ffffffffffffffffffffffff539da488a98b4fe5ddfe0cbe162c5cd9f83b76c2de8000000000000⟩
private theorem poly320 : (p320).test ⟨0,2,4,0⟩ 292 = true := by decide +kernel
private def c320 : Splits := [(681,[688, 695, 709, 738, 796, 911])]
private theorem oj320 : Curve.complete j320 682 p320 :=
  standalone (s := c320) (by decide +kernel)
private theorem gj320 : test .joint ⟨0,2,4,0⟩ j320 :=
  from_curve oj320 poly320 (by decide +kernel)
private theorem of320 : Curve.complete f320 682 p320 :=
  oj320
private theorem gf320 : test .full ⟨0,2,4,0⟩ f320 :=
  from_curve of320 poly320 (by decide +kernel)

theorem g320 : ∀ m, allowed m ⟨0,2,4,0⟩ → test m ⟨0,2,4,0⟩ (select m (Scalar.Kind.key ⟨0,2,4,0⟩))
  | .joint, _ => gj320
  | .full, _ => gf320
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p321 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c00800000000000000000000000000000000000000010a71de677510e419347bc5734cd98c8c33b80007fffffffffffffffffffffffffffffffffffffb91922cd78f2ea93f7a14ec52cc6cd8e357570000080000000000000000000000000000000000045c2bc2479b8205c5617c6a80b6980e341459f64ad6b80000000000000000000000000000000023cfc659708c20043edb1ba6f857b54ae18ba0ceaff31007ffffffffffffffffffffffffffffff61e52f007207213dbc51f3d85a78648f2b3682669b67000008000000000000000000000000000121dfcf771ecd7242fddc619a19ea407eb734fe9ceb5400000007ffffffffffffffffffffffffff0b8b1ebc54fb926873b5761828938b419df7cc415a600000000007ffffffffffffffffffffffffe9ed8d8df90ef4c02cd3649ea39d3259f83b76c2de8000000000000⟩
private theorem poly321 : (p321).test ⟨0,2,4,1⟩ 292 = true := by decide +kernel
private def c321 : Splits := []
private theorem oj321 : Curve.complete j321 448 p321 :=
  standalone (s := c321) (by decide +kernel)
private theorem gj321 : test .joint ⟨0,2,4,1⟩ j321 :=
  from_curve oj321 poly321 (by decide +kernel)
private def cf321 : Patch := ⟨1,214,234,[]⟩
private theorem of321 : Curve.complete f321 215 p321 :=
  transfer_sound (w := cf321) oj321 (by decide +kernel)
private theorem gf321 : test .full ⟨0,2,4,1⟩ f321 :=
  from_curve of321 poly321 (by decide +kernel)

theorem g321 : ∀ m, allowed m ⟨0,2,4,1⟩ → test m ⟨0,2,4,1⟩ (select m (Scalar.Kind.key ⟨0,2,4,1⟩))
  | .joint, _ => gj321
  | .full, _ => gf321
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
