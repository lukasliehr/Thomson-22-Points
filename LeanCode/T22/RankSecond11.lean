import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p339 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000f693ca0f821afc691a4c506b4cd98c8c33b80007fffffffffffffffffffffffffffffffffffffd7fb596f5ec7b1bf9b5b9af87cc6cd8e35757000007fffffffffffffffffffffffffffffffffff06fcebde4af1e53bf71585a35b6980e341459f64ad6b80000000000000000000000000000000091323a739d97971dc70723c4ae27b54ae18ba0ceaff31007fffffffffffffffffffffffffffffe0f4b71a0fb9d0c695909b1b2fcb5e48f2b3682669b670000080000000000000000000000000003642e2f0ed39c1ba4f7254cbce033407eb734fe9ceb5400000007fffffffffffffffffffffffffd0bd2f0ba14043bb13284aa5d702b2f419df7cc415a600000000008000000000000000000000000d5f06b14807b5f9f164d8dcb47af65d9f83b76c2de8000000000000⟩
private theorem poly339 : (p339).test ⟨0,2,5,3⟩ 292 = true := by decide +kernel
private def c339 : Splits := [(401,[955, 959, 968, 986, 1021, 1091, 1231])]
private theorem oj339 : Curve.complete j339 402 p339 :=
  standalone (s := c339) (by decide +kernel)
private theorem gj339 : test .joint ⟨0,2,5,3⟩ j339 :=
  from_curve oj339 poly339 (by decide +kernel)
private def cf339 : Patch := ⟨75,334,66,[(412,[970, 987, 1022, 1091, 1229])]⟩
private theorem of339 : Curve.complete f339 413 p339 :=
  transfer_sound (w := cf339) oj339 (by decide +kernel)
private theorem gf339 : test .full ⟨0,2,5,3⟩ f339 :=
  from_curve of339 poly339 (by decide +kernel)

theorem g339 : ∀ m, allowed m ⟨0,2,5,3⟩ → test m ⟨0,2,5,3⟩ (select m (Scalar.Kind.key ⟨0,2,5,3⟩))
  | .joint, _ => gj339
  | .full, _ => gf339
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p340 : Curve.Power := ⟨307486251780192099080856856058497307709425057792000000,0x8000000000000000000000000000000000000000000000064ae3d8b455ba698241d14764713e2ae07fffffffffffffffffffffffffffffffffffffffffff68b8df456d2c47583e3b4031e51bd7ef1400800000000000000000000000000000000000000004f3202230c05aae90862f913c448842ebbe80007ffffffffffffffffffffffffffffffffffffff7684ac40bb9c9db63e4b3f0d99799da11d1d000007fffffffffffffffffffffffffffffffffff7af1d18fe4696b93b14b37b09478804bc06c8a76e47980000000000000000000000000000000041f6a8149a9257ee7f30769a70313c6e4b2e8aef8ffbb007ffffffffffffffffffffffffffffff230d1fe2d18ee760553db525576976da63bcd62233cd0000080000000000000000000000000001802eb7908eb2b6f3c24a212548a77ad4e7bc54def91c00000007fffffffffffffffffffffffffeaf661c763fd91aebd506c1b823ad9715df52996b1e200000000008000000000000000000000000796ac6b34555017dcc60f739470abe7352be7ceb9f8000000000000⟩
private theorem poly340 : (p340).test ⟨0,2,5,4⟩ 292 = true := by decide +kernel
private def c340 : Splits := [(24,[308, 321, 347, 399, 503]),(397,[1086, 1089, 1096, 1109, 1136, 1190, 1297])]
private theorem oj340 : Curve.complete j340 398 p340 :=
  standalone (s := c340) (by decide +kernel)
private theorem gj340 : test .joint ⟨0,2,5,4⟩ j340 :=
  from_curve oj340 poly340 (by decide +kernel)
private def cf340 : Patch := ⟨102,370,26,[(476,[1112, 1138, 1191, 1296])]⟩
private theorem of340 : Curve.complete f340 477 p340 :=
  transfer_sound (w := cf340) oj340 (by decide +kernel)
private theorem gf340 : test .full ⟨0,2,5,4⟩ f340 :=
  from_curve of340 poly340 (by decide +kernel)

theorem g340 : ∀ m, allowed m ⟨0,2,5,4⟩ → test m ⟨0,2,5,4⟩ (select m (Scalar.Kind.key ⟨0,2,5,4⟩))
  | .joint, _ => gj340
  | .full, _ => gf340
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p341 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000e49842c2c607050d1805860b4cd98c8c33b80007ffffffffffffffffffffffffffffffffffffff4766728e7930964bc009cac9cc6cd8e35757000007ffffffffffffffffffffffffffffffffffddaadfd810f86a03a30adc8801f6980e341459f64ad6b800000000000000000000000000000000fa95b60801d67879341ba3d9f2ffb54ae18ba0ceaff31007fffffffffffffffffffffffffffffcc3034dafedbc5fd8a6688d2d0fc2e48f2b3682669b6700000800000000000000000000000000059cea1e5484942e1196977a22d3b9a07eb734fe9ceb5400000007fffffffffffffffffffffffffb1091ba0b6b1265d5cba3dff365e65b419df7cc415a60000000000800000000000000000000000202903d1f1f82a953b3f83d8c629110d9f83b76c2de8000000000000⟩
private theorem poly341 : (p341).test ⟨0,2,5,5⟩ 292 = true := by decide +kernel
private def c341 : Splits := [(5,[286, 294, 309, 339, 400, 522, 643, 704, 734, 749, 757, 761])]
private theorem oj341 : Curve.complete j341 397 p341 :=
  standalone (s := c341) (by decide +kernel)
private theorem gj341 : test .joint ⟨0,2,5,5⟩ j341 :=
  from_curve oj341 poly341 (by decide +kernel)
private def cf341 : Patch := ⟨119,388,7,[(511,[1168, 1179, 1201, 1245, 1332])]⟩
private theorem of341 : Curve.complete f341 512 p341 :=
  transfer_sound (w := cf341) oj341 (by decide +kernel)
private theorem gf341 : test .full ⟨0,2,5,5⟩ f341 :=
  from_curve of341 poly341 (by decide +kernel)

theorem g341 : ∀ m, allowed m ⟨0,2,5,5⟩ → test m ⟨0,2,5,5⟩ (select m (Scalar.Kind.key ⟨0,2,5,5⟩))
  | .joint, _ => gj341
  | .full, _ => gf341
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p342 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000db9a7f1c67fd095f16e220db4cd98c8c33b80008000000000000000000000000000000000000002b3ee05abf8b5374c531d86acc6cd8e35757000007ffffffffffffffffffffffffffffffffffd4486865271d0fdb94d79e9ee816980e341459f64ad6b8000000000000000000000000000000012f4773d233f5e926eaa5e3e4956bb54ae18ba0ceaff31007fffffffffffffffffffffffffffffc1cdf3bb766cc09904d17faea1949648f2b3682669b670000080000000000000000000000000006b94815f75d103747e65090d5cd7cd07eb734fe9ceb5400000007fffffffffffffffffffffffffa12f11eb416997ae818337abe60c3f1419df7cc415a60000000000800000000000000000000000298e026246f064e2e02cd956cf001e659f83b76c2de8000000000000⟩
private theorem poly342 : (p342).test ⟨0,2,5,6⟩ 292 = true := by decide +kernel
private def c342 : Splits := [(0,[537, 667, 732, 765, 781, 789]),(397,[1213, 1233, 1273, 1352])]
private theorem oj342 : Curve.complete j342 398 p342 :=
  standalone (s := c342) (by decide +kernel)
private theorem gj342 : test .joint ⟨0,2,5,6⟩ j342 :=
  from_curve oj342 poly342 (by decide +kernel)
private def cf342 : Patch := ⟨130,394,2,[(0,[613, 641, 655, 662])]⟩
private theorem of342 : Curve.complete f342 530 p342 :=
  transfer_sound (w := cf342) oj342 (by decide +kernel)
private theorem gf342 : test .full ⟨0,2,5,6⟩ f342 :=
  from_curve of342 poly342 (by decide +kernel)

theorem g342 : ∀ m, allowed m ⟨0,2,5,6⟩ → test m ⟨0,2,5,6⟩ (select m (Scalar.Kind.key ⟨0,2,5,6⟩))
  | .joint, _ => gj342
  | .full, _ => gf342
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p352 : Curve.Power := ⟨307486251780192099080856856058497307709425057792000000,0x8000000000000000000000000000000000000000000000064ae3d8b455ba698241d14764713e2ae07fffffffffffffffffffffffffffffffffffffffffff68b8df456d2c47583e3b4031e51bd7ef1400800000000000000000000000000000000000000005a8e2d52771cffb501ef471bc448842ebbe80007fffffffffffffffffffffffffffffffffffffe538a495cf8ab49a247dcba3299799da11d1d000008000000000000000000000000000000000003cfecfd5bae7f235580789d24078804bc06c8a76e4797fffffffffffffffffffffffffffffffffd0953339aac9e463f7ff939bd493c6e4b2e8aef8ffbb007fffffffffffffffffffffffffffffffe775a0962a18cff91716e497a70f6da63bcd62233cd0000080000000000000000000000000000083792d2c4aa325275f0422041e41ad4e7bc54def91c00000008000000000000000000000000000014992428787e8a262c9d8e9b24f715df52996b1e200000000007ffffffffffffffffffffffff9b7693d57e1c86137c89aa870d8479f352be7ceb9f8000000000000⟩
private theorem poly352 : (p352).test ⟨0,2,6,0⟩ 292 = true := by decide +kernel
private def c352 : Splits := [(695,[696, 698, 701, 708, 722, 750, 806, 918])]
private theorem oj352 : Curve.complete j352 696 p352 :=
  standalone (s := c352) (by decide +kernel)
private theorem gj352 : test .joint ⟨0,2,6,0⟩ j352 :=
  from_curve oj352 poly352 (by decide +kernel)
private theorem of352 : Curve.complete f352 696 p352 :=
  oj352
private theorem gf352 : test .full ⟨0,2,6,0⟩ f352 :=
  from_curve of352 poly352 (by decide +kernel)

theorem g352 : ∀ m, allowed m ⟨0,2,6,0⟩ → test m ⟨0,2,6,0⟩ (select m (Scalar.Kind.key ⟨0,2,6,0⟩))
  | .joint, _ => gj352
  | .full, _ => gf352
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p353 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c008000000000000000000000000000000000000000106acc451074d037104aa70234cd98c8c33b80007fffffffffffffffffffffffffffffffffffffbde7749e3305c9a0fdcbe3c38cc6cd8e357570000080000000000000000000000000000000000020d4f8529302341f24e2bee5236980e341459f64ad6b8000000000000000000000000000000002bcdb76502254b80750a2bb7da47b54ae18ba0ceaff31007ffffffffffffffffffffffffffffff5541fc23a0f450b65b03b89978d9648f2b3682669b6700000800000000000000000000000000013504b01b267aa02db189dd13bf6f807eb734fe9ceb5400000007ffffffffffffffffffffffffff029d301524f090b0bf157376cc4c7b419df7cc415a600000000007ffffffffffffffffffffffff68b3a485c9d93714c4725775b5fe4359f83b76c2de8000000000000⟩
private theorem poly353 : (p353).test ⟨0,2,6,1⟩ 292 = true := by decide +kernel
private def c353 : Splits := [(413,[645, 648, 654, 667, 693, 745, 849, 1056])]
private theorem oj353 : Curve.complete j353 414 p353 :=
  standalone (s := c353) (by decide +kernel)
private theorem gj353 : test .joint ⟨0,2,6,1⟩ j353 :=
  from_curve oj353 poly353 (by decide +kernel)
private def cf353 : Patch := ⟨1,180,234,[]⟩
private theorem of353 : Curve.complete f353 181 p353 :=
  transfer_sound (w := cf353) oj353 (by decide +kernel)
private theorem gf353 : test .full ⟨0,2,6,1⟩ f353 :=
  from_curve of353 poly353 (by decide +kernel)

theorem g353 : ∀ m, allowed m ⟨0,2,6,1⟩ → test m ⟨0,2,6,1⟩ (select m (Scalar.Kind.key ⟨0,2,6,1⟩))
  | .joint, _ => gj353
  | .full, _ => gf353
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p354 : Curve.Power := ⟨922458755340576297242570568175491923128275173376000000,0x800000000000000000000000000000000000000000000012e0ab8a1d012f3c86c573d62d53ba80a07ffffffffffffffffffffffffffffffffffffffffffe3a2a9dd04784d608bab1c095af5387cd3c0080000000000000000000000000000000000000000fdaf00aaa94307c303870af34cd98c8c33b80007fffffffffffffffffffffffffffffffffffffcc24fb7af76b75738e1e649d9cc6cd8e35757000007fffffffffffffffffffffffffffffffffff8aad8123f54c919e41aee053856980e341459f64ad6b800000000000000000000000000000000607f752f3444bc2e2b946bc27cb3b54ae18ba0ceaff31007fffffffffffffffffffffffffffffeaf1dea2b1a03fa6e01b32656825fe48f2b3682669b6700000800000000000000000000000000025162a7bdfef6a9640142f3c6b932b07eb734fe9ceb5400000007fffffffffffffffffffffffffe04fc94bdd077a5c30ba50e41c72a11419df7cc415a600000000007ffffffffffffffffffffffffff038d8b195cdbef1347af56436f18d9f83b76c2de8000000000000⟩
private theorem poly354 : (p354).test ⟨0,2,6,2⟩ 292 = true := by decide +kernel
private def c354 : Splits := [(470,[729, 732, 738, 750, 775, 824, 922, 1118])]
private theorem oj354 : Curve.complete j354 471 p354 :=
  standalone (s := c354) (by decide +kernel)
private theorem gj354 : test .joint ⟨0,2,6,2⟩ j354 :=
  from_curve oj354 poly354 (by decide +kernel)
private def cf354 : Patch := ⟨1,210,259,[]⟩
private theorem of354 : Curve.complete f354 215 p354 :=
  transfer_sound (w := cf354) oj354 (by decide +kernel)
private theorem gf354 : test .full ⟨0,2,6,2⟩ f354 :=
  from_curve of354 poly354 (by decide +kernel)

theorem g354 : ∀ m, allowed m ⟨0,2,6,2⟩ → test m ⟨0,2,6,2⟩ (select m (Scalar.Kind.key ⟨0,2,6,2⟩))
  | .joint, _ => gj354
  | .full, _ => gf354
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p355 : Curve.Power := ⟨307486251780192099080856856058497307709425057792000000,0x8000000000000000000000000000000000000000000000064ae3d8b455ba698241d14764713e2ae07fffffffffffffffffffffffffffffffffffffffffff68b8df456d2c47583e3b4031e51bd7ef140080000000000000000000000000000000000000000519069ac1913040700cbe1ebc448842ebbe80007ffffffffffffffffffffffffffffffffffffff3762b7293f0606cb4d04c7d399799da11d1d000007fffffffffffffffffffffffffffffffffffa6d758a71d324fb474d3ab40a278804bc06c8a76e47980000000000000000000000000000000031bb10fdcccc0ef3f60a39445fb53c6e4b2e8aef8ffbb007ffffffffffffffffffffffffffffff58534810dbb136b73820dc0683f776da63bcd62233cd000008000000000000000000000000000124958a759d263b88c5a958d33ba74ad4e7bc54def91c00000007ffffffffffffffffffffffffff0273fdccd3ff939c72bc385996028d15df52996b1e20000000000800000000000000000000000031c67cdacda02aedcb5f02679af54f7352be7ceb9f8000000000000⟩
private theorem poly355 : (p355).test ⟨0,2,6,3⟩ 292 = true := by decide +kernel
private def c355 : Splits := [(587,[855, 858, 863, 873, 894, 935, 1017, 1182])]
private theorem oj355 : Curve.complete j355 588 p355 :=
  standalone (s := c355) (by decide +kernel)
private theorem gj355 : test .joint ⟨0,2,6,3⟩ j355 :=
  from_curve oj355 poly355 (by decide +kernel)
private def cf355 : Patch := ⟨1,316,270,[(320,[856, 857, 860, 865, 875, 895, 936, 1017, 1180])]⟩
private theorem of355 : Curve.complete f355 321 p355 :=
  transfer_sound (w := cf355) oj355 (by decide +kernel)
private theorem gf355 : test .full ⟨0,2,6,3⟩ f355 :=
  from_curve of355 poly355 (by decide +kernel)

theorem g355 : ∀ m, allowed m ⟨0,2,6,3⟩ → test m ⟨0,2,6,3⟩ (select m (Scalar.Kind.key ⟨0,2,6,3⟩))
  | .joint, _ => gj355
  | .full, _ => gf355
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
