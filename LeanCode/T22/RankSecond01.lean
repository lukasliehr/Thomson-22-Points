import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p33 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x80000000000000000000000000000000000000000000000263d106ecc6a38ac4fdbc99ae39902f987fffffffffffffffffffffffffffffffffffffffffffc822912d451297c1a8a31d659841574a9800800000000000000000000000000000000000000001f1a5041b2b48a0b1211a619dc28621b10c20007ffffffffffffffffffffffffffffffffffffff9259f4337f3152d2c282cac11825a19ddeecc00007ffffffffffffffffffffffffffffffffffff738129faf8f243b97040a66f406d40b4774b87ad0bb8000000000000000000000000000000000a7e66cf6804db3a261c1eb30a54f3c0e69d07bc49aec007ffffffffffffffffffffffffffffffd889e4c8152c1182d474732666ec27970d35327d1d180000080000000000000000000000000000466ed5797b235dab369b3ad425aa6e227da8888b402000000007ffffffffffffffffffffffffffc38309f7a376d3b4133ee25af2961089ea968ddee1d000000000080000000000000000000000001ae79eb6d484ff0366095cb5106eeea1858389fc873000000000000⟩
private theorem poly33 : (p33).test ⟨0,0,2,1⟩ 292 = true := by decide +kernel
private def c33 : Splits := [(28,[258, 259, 261, 265, 274, 292, 327, 398, 539]),(165,[960, 962, 966, 974, 990, 1022, 1086, 1214])]
private theorem oj33 : Curve.complete j33 166 p33 :=
  standalone (s := c33) (by decide +kernel)
private theorem gj33 : test .joint ⟨0,0,2,1⟩ j33 :=
  from_curve oj33 poly33 (by decide +kernel)
private def cf33 : Patch := ⟨89,136,30,[]⟩
private theorem of33 : Curve.complete f33 225 p33 :=
  transfer_sound (w := cf33) oj33 (by decide +kernel)
private theorem gf33 : test .full ⟨0,0,2,1⟩ f33 :=
  from_curve of33 poly33 (by decide +kernel)

theorem g33 : ∀ m, allowed m ⟨0,0,2,1⟩ → test m ⟨0,0,2,1⟩ (select m (Scalar.Kind.key ⟨0,0,2,1⟩))
  | .joint, _ => gj33
  | .full, _ => gf33
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p34 : Curve.Power := ⟨76871562945048024770214214014624326927356264448000000,0x800000000000000000000000000000000000000000000000cbf057a442368396ff3edde4bddaba887fffffffffffffffffffffffffffffffffffffffffffed60db0f17063295e2e109cc8815c7c3880080000000000000000000000000000000000000000099e4a72b3bb590a85ed9999f40d760905960007ffffffffffffffffffffffffffffffffffffffee700537859800b456999a0dc80c8b349fa4400007ffffffffffffffffffffffffffffffffffff08f66f1580b3e891f67b0eb842cf15917d192d39ae980000000000000000000000000000000007e39cc0a6d99277313f8f91e64ffbeaf789ad3ec33a4007ffffffffffffffffffffffffffffffe5004ac3512553faea0ac4dc8dc497dd046710d45f0800000800000000000000000000000000002f2cc676106b7552ee2dd5804c091360d48d82d9156000000007ffffffffffffffffffffffffffd6b3a10b44c832fd8ccb9859e5c47cadf8dcd9f4f5f00000000008000000000000000000000000157e8852b821f813533f90e466990c0081d683542d1000000000000⟩
private theorem poly34 : (p34).test ⟨0,0,2,2⟩ 292 = true := by decide +kernel
private def c34 : Splits := [(0,[568, 724, 802, 841, 860, 870, 875])]
private theorem oj34 : Curve.complete j34 277 p34 :=
  standalone (s := c34) (by decide +kernel)
private theorem gj34 : test .joint ⟨0,0,2,2⟩ j34 :=
  from_curve oj34 poly34 (by decide +kernel)
private def cf34 : Patch := ⟨128,268,2,[(0,[634, 694, 724, 739, 746, 750, 752])]⟩
private theorem of34 : Curve.complete f34 398 p34 :=
  transfer_sound (w := cf34) oj34 (by decide +kernel)
private theorem gf34 : test .full ⟨0,0,2,2⟩ f34 :=
  from_curve of34 poly34 (by decide +kernel)

theorem g34 : ∀ m, allowed m ⟨0,0,2,2⟩ → test m ⟨0,0,2,2⟩ (select m (Scalar.Kind.key ⟨0,0,2,2⟩))
  | .joint, _ => gj34
  | .full, _ => gf34
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p35 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x80000000000000000000000000000000000000000000000263d106ecc6a38ac4fdbc99ae39902f987fffffffffffffffffffffffffffffffffffffffffffc822912d451297c1a8a31d659841574a9800800000000000000000000000000000000000000001a9b6e6e83af8c34117ff381dc28621b10c200080000000000000000000000000000000000000004462b19a25eb1674516d1919825a19ddeecc00007fffffffffffffffffffffffffffffffffffac24570860b452fb256a1b1e2506d40b4774b87ad0bb80000000000000000000000000000000024d745b48114939101613eb85b8af3c0e69d07bc49aec007ffffffffffffffffffffffffffffff8577dbcbd1b3e65ea7cc2a04ebaf67970d35327d1d180000080000000000000000000000000000d49dd14ae76162465e77c62da28c06227da8888b402000000007ffffffffffffffffffffffffff44b2bc4bf93a5e3d3986afc07004db89ea968ddee1d00000000008000000000000000000000000660f93397c46d1708d7408a557275961858389fc873000000000000⟩
private theorem poly35 : (p35).test ⟨0,0,2,3⟩ 292 = true := by decide +kernel
private def c35 : Splits := [(327,[1222, 1224, 1229, 1238, 1256, 1292, 1365])]
private theorem oj35 : Curve.complete j35 328 p35 :=
  standalone (s := c35) (by decide +kernel)
private theorem gj35 : test .joint ⟨0,0,2,3⟩ j35 :=
  from_curve oj35 poly35 (by decide +kernel)
private def cf35 : Patch := ⟨141,324,2,[(0,[645, 700, 727, 741, 748])]⟩
private theorem of35 : Curve.complete f35 469 p35 :=
  transfer_sound (w := cf35) oj35 (by decide +kernel)
private theorem gf35 : test .full ⟨0,0,2,3⟩ f35 :=
  from_curve of35 poly35 (by decide +kernel)

theorem g35 : ∀ m, allowed m ⟨0,0,2,3⟩ → test m ⟨0,0,2,3⟩ (select m (Scalar.Kind.key ⟨0,0,2,3⟩))
  | .joint, _ => gj35
  | .full, _ => gf35
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p36 : Curve.Power := ⟨230614688835144074310642642043872980782068793344000000,0x80000000000000000000000000000000000000000000000263d106ecc6a38ac4fdbc99ae39902f987fffffffffffffffffffffffffffffffffffffffffffc822912d451297c1a8a31d659841574a980080000000000000000000000000000000000000000185bfd84ec2d0d4891371a35dc28621b10c20008000000000000000000000000000000000000003d3c468cb3f560b18660d4f9d825a19ddeecc00007fffffffffffffffffffffffffffffffffff869a793cb946ea5aec9d2379bd86d40b4774b87ad0bb8000000000000000000000000000000003203b5270d9c6fbc6f03cebb0425f3c0e69d07bc49aec007ffffffffffffffffffffffffffffff5beed74daff7d0cc917805742e1107970d35327d1d1800000800000000000000000000000000011bb54f339d806493f2660bda60fcd2227da8888b402000000007ffffffffffffffffffffffffff054a9576241c2381ccaa96732ebc4109ea968ddee1d000000000080000000000000000000000008ba38d7ad027baa721295e9d7a838ec1858389fc873000000000000⟩
private theorem poly36 : (p36).test ⟨0,0,2,4⟩ 292 = true := by decide +kernel
private def c36 : Splits := [(0,[586, 743, 822, 861, 881, 891, 896])]
private theorem oj36 : Curve.complete j36 354 p36 :=
  standalone (s := c36) (by decide +kernel)
private theorem gj36 : test .joint ⟨0,0,2,4⟩ j36 :=
  from_curve oj36 poly36 (by decide +kernel)
private def cf36 : Patch := ⟨148,350,2,[(0,[650, 702, 728, 741, 748, 751]),(501,[1258, 1262, 1270, 1286, 1317, 1380])]⟩
private theorem of36 : Curve.complete f36 502 p36 :=
  transfer_sound (w := cf36) oj36 (by decide +kernel)
private theorem gf36 : test .full ⟨0,0,2,4⟩ f36 :=
  from_curve of36 poly36 (by decide +kernel)

theorem g36 : ∀ m, allowed m ⟨0,0,2,4⟩ → test m ⟨0,0,2,4⟩ (select m (Scalar.Kind.key ⟨0,0,2,4⟩))
  | .joint, _ => gj36
  | .full, _ => gf36
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p48 : Curve.Power := ⟨153743125890096049540428428029248653854712528896000000,0x80000000000000000000000000000000000000000000000285555d76d0d6e23fd80d2ea9e7def7e07fffffffffffffffffffffffffffffffffffffffffffc1f554c04546c1a8f99fb8e93819b534c60080000000000000000000000000000000000000000273d46c843986bb1ea1492e4be33faaa12000007ffffffffffffffffffffffffffffffffffffff2efa0838fbe25712aa0111ade859b9e93f150000080000000000000000000000000000000000026d1a9cc8c4b8cbb5dfe05b070cdc33d0cf5b59805397fffffffffffffffffffffffffffffffffc0ae9574fec453a77b299a9d097955a438f19e1bd038008000000000000000000000000000000036fed936f08443cf1d896687ad6f46b9b2575c4cd84000007fffffffffffffffffffffffffffffe9cd6b88666731830bd6a79faf04e24736888f03124000000080000000000000000000000000002320eb972b741fce4e44010937b4e69d0027a219c000000000007fffffffffffffffffffffffff4f1efc14aad80fe60c596d6d3feb8b55db71252aee000000000000⟩
private theorem poly48 : (p48).test ⟨0,0,3,0⟩ 292 = true := by decide +kernel
private def c48 : Splits := [(112,[220, 224, 233, 242, 246]),(556,[695, 697, 701, 708, 722, 750, 806, 918])]
private theorem oj48 : Curve.complete j48 557 p48 :=
  standalone (s := c48) (by decide +kernel)
private theorem gj48 : test .joint ⟨0,0,3,0⟩ j48 :=
  from_curve oj48 poly48 (by decide +kernel)
private theorem of48 : Curve.complete f48 557 p48 :=
  oj48
private theorem gf48 : test .full ⟨0,0,3,0⟩ f48 :=
  from_curve of48 poly48 (by decide +kernel)

theorem g48 : ∀ m, allowed m ⟨0,0,3,0⟩ → test m ⟨0,0,3,0⟩ (select m (Scalar.Kind.key ⟨0,0,3,0⟩))
  | .joint, _ => gj48
  | .full, _ => gf48
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p49 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e5200800000000000000000000000000000000000000007138f2859bc4453ebdac06163a9beffe36000007fffffffffffffffffffffffffffffffffffffdfeda4f9116d463cc80973bda390d2dbbbd3f00000800000000000000000000000000000000000296141ce5607d4f1a86021c8836949b726e120c80fab8000000000000000000000000000000000e799aeb08d48806425ced02c2fcc00ecaad4da5370a8007ffffffffffffffffffffffffffffffb73dbfbe09a0a192a8e17a17f5481d42d170614e688c00000800000000000000000000000000008a057ffaff715de3ba14cac76db2826d5a399ad0936c00000007ffffffffffffffffffffffffff87c5de80ade9507fd4f48d9737e0b63d70076e64d400000000000800000000000000000000000029fdc3c687ca556849bb7074c2b494e0192536f80ca000000000000⟩
private theorem poly49 : (p49).test ⟨0,0,3,1⟩ 292 = true := by decide +kernel
private def c49 : Splits := [(51,[281, 283, 286, 292, 304, 328, 377, 474, 571, 619, 643, 655, 661, 664, 666]),(211,[832, 837, 847, 867, 907, 987, 1148])]
private theorem oj49 : Curve.complete j49 212 p49 :=
  standalone (s := c49) (by decide +kernel)
private theorem gj49 : test .joint ⟨0,0,3,1⟩ j49 :=
  from_curve oj49 poly49 (by decide +kernel)
private def cf49 : Patch := ⟨68,159,53,[]⟩
private theorem of49 : Curve.complete f49 227 p49 :=
  transfer_sound (w := cf49) oj49 (by decide +kernel)
private theorem gf49 : test .full ⟨0,0,3,1⟩ f49 :=
  from_curve of49 poly49 (by decide +kernel)

theorem g49 : ∀ m, allowed m ⟨0,0,3,1⟩ → test m ⟨0,0,3,1⟩ (select m (Scalar.Kind.key ⟨0,0,3,1⟩))
  | .joint, _ => gj49
  | .full, _ => gf49
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p50 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e5200800000000000000000000000000000000000000006cba10b26cbf4767bd1a537e3a9beffe36000007fffffffffffffffffffffffffffffffffffffe70c686773a01c261032b42aab90d2dbbbd3f000007fffffffffffffffffffffffffffffffffffde4d8637072d03b136c6327fb46949b726e120c80fab80000000000000000000000000000000028d279d021e4405d1da20d081432c00ecaad4da5370a8007ffffffffffffffffffffffffffffff642bb6c1c628766e7c3930f67a0b5d42d170614e688c000008000000000000000000000000000118347bcc6baf627ee1f15620ea941a6d5a399ad0936c00000007ffffffffffffffffffffffffff08f590d503acdb08fb3c5afcb54f813d70076e64d40000000000080000000000000000000000007525b8492f8c27d571261c65096cffa0192536f80ca000000000000⟩
private theorem poly50 : (p50).test ⟨0,0,3,2⟩ 292 = true := by decide +kernel
private def c50 : Splits := [(0,[534, 673, 743, 778, 795, 804, 808, 810])]
private theorem oj50 : Curve.complete j50 270 p50 :=
  standalone (s := c50) (by decide +kernel)
private theorem gj50 : test .joint ⟨0,0,3,2⟩ j50 :=
  from_curve oj50 poly50 (by decide +kernel)
private def cf50 : Patch := ⟨123,261,2,[]⟩
private theorem of50 : Curve.complete f50 386 p50 :=
  transfer_sound (w := cf50) oj50 (by decide +kernel)
private theorem gf50 : test .full ⟨0,0,3,2⟩ f50 :=
  from_curve of50 poly50 (by decide +kernel)

theorem g50 : ∀ m, allowed m ⟨0,0,3,2⟩ → test m ⟨0,0,3,2⟩ (select m (Scalar.Kind.key ⟨0,0,3,2⟩))
  | .joint, _ => gj50
  | .full, _ => gf50
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p51 : Curve.Power := ⟨153743125890096049540428428029248653854712528896000000,0x80000000000000000000000000000000000000000000000285555d76d0d6e23fd80d2ea9e7def7e07fffffffffffffffffffffffffffffffffffffffffffc1f554c04546c1a8f99fb8e93819b534c6008000000000000000000000000000000000000000022be64f514936ddae982e04cbe33faaa12000007ffffffffffffffffffffffffffffffffffffffa0e63f1f1f0fb5a72c95187e6859b9e93f15000007fffffffffffffffffffffffffffffffffffdbbdee353d70bb7aec641667a1cdc33d0cf5b59805398000000000000000000000000000000001663c83c68fbfd9152f7b9af21cd955a438f19e1bd038007ffffffffffffffffffffffffffffffb05de4972b901918c5304d46ff9a346b9b2575c4cd8400000800000000000000000000000000008ccbd289f2a477b35899f5d377d1e624736888f0312400000007ffffffffffffffffffffffffff8361c10dc87acc860b2c0d7610ea1969d0027a219c0000000000080000000000000000000000004019e443f26f536b883042c71ab723755db71252aee000000000000⟩
private theorem poly51 : (p51).test ⟨0,0,3,3⟩ 292 = true := by decide +kernel
private def c51 : Splits := [(325,[1181, 1184, 1189, 1199, 1220, 1262, 1345])]
private theorem oj51 : Curve.complete j51 326 p51 :=
  standalone (s := c51) (by decide +kernel)
private theorem gj51 : test .joint ⟨0,0,3,3⟩ j51 :=
  from_curve oj51 poly51 (by decide +kernel)
private def cf51 : Patch := ⟨140,322,2,[(0,[626, 671, 694, 705, 711]),(464,[1182, 1185, 1190, 1200, 1220, 1261, 1343])]⟩
private theorem of51 : Curve.complete f51 465 p51 :=
  transfer_sound (w := cf51) oj51 (by decide +kernel)
private theorem gf51 : test .full ⟨0,0,3,3⟩ f51 :=
  from_curve of51 poly51 (by decide +kernel)

theorem g51 : ∀ m, allowed m ⟨0,0,3,3⟩ → test m ⟨0,0,3,3⟩ (select m (Scalar.Kind.key ⟨0,0,3,3⟩))
  | .joint, _ => gj51
  | .full, _ => gf51
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p52 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e52008000000000000000000000000000000000000000063bc4d0c0eb54bb9bbf6ee4e3a9beffe36000007ffffffffffffffffffffffffffffffffffffff549ef443805c7f8a0853504bb90d2dbbbd3f000007fffffffffffffffffffffffffffffffffff48260f0869776130539253ee166949b726e120c80fab8000000000000000000000000000000005d84379a5403b10ad42c4d12b69ec00ecaad4da5370a8007fffffffffffffffffffffffffffffebe07a4c93f38202622e89eb38391dd42d170614e688c00000800000000000000000000000000023492736f442b6bb531aa6cd3e4574a6d5a399ad0936c00000007fffffffffffffffffffffffffe0b54f57daf33f01b47cbf5c7b02d173d70076e64d40000000000080000000000000000000000010b75a14e7f0fccafbffb744596ddd520192536f80ca000000000000⟩
private theorem poly52 : (p52).test ⟨0,0,3,4⟩ 292 = true := by decide +kernel
private def c52 : Splits := [(0,[572, 723, 798, 836, 855, 864, 869]),(353,[1230, 1234, 1243, 1261, 1297, 1368])]
private theorem oj52 : Curve.complete j52 354 p52 :=
  standalone (s := c52) (by decide +kernel)
private theorem gj52 : test .joint ⟨0,0,3,4⟩ j52 :=
  from_curve oj52 poly52 (by decide +kernel)
private def cf52 : Patch := ⟨148,350,2,[(0,[637, 682, 705, 716, 722, 725, 726])]⟩
private theorem of52 : Curve.complete f52 503 p52 :=
  transfer_sound (w := cf52) oj52 (by decide +kernel)
private theorem gf52 : test .full ⟨0,0,3,4⟩ f52 :=
  from_curve of52 poly52 (by decide +kernel)

theorem g52 : ∀ m, allowed m ⟨0,0,3,4⟩ → test m ⟨0,0,3,4⟩ (select m (Scalar.Kind.key ⟨0,0,3,4⟩))
  | .joint, _ => gj52
  | .full, _ => gf52
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p64 : Curve.Power := ⟨461229377670288148621285284087745961564137586688000000,0x800000000000000000000000000000000000000000000007900018647284a6bf88278bfdb79ce7a07fffffffffffffffffffffffffffffffffffffffffff45dffe40cfd444faecdf2abba84d1f9e52008000000000000000000000000000000000000000074c68dd32f584aebb249635a3a9beffe36000007fffffffffffffffffffffffffffffffffffffda0275feddbf2816c16ad8903390d2dbbbd3f000008000000000000000000000000000000000006b398c712b352b22cdaccf20986949b726e120c80fab7fffffffffffffffffffffffffffffffff6203848d42b1a8e74a39101aa42c00ecaad4da5370a80080000000000000000000000000000000726fc0318d41894fd363469b81d1d42d170614e688c0000080000000000000000000000000000009fbc52951ea4c33f239e4c5a323a6d5a399ad0936c0000000800000000000000000000000000045ab0828c230588c184bf896360273d70076e64d4000000000007ffffffffffffffffffffffffbe875501d43b13904838813a40946e60192536f80ca000000000000⟩
private theorem poly64 : (p64).test ⟨0,0,4,0⟩ 292 = true := by decide +kernel
private def c64 : Splits := []
private theorem oj64 : Curve.complete j64 705 p64 :=
  standalone (s := c64) (by decide +kernel)
private theorem gj64 : test .joint ⟨0,0,4,0⟩ j64 :=
  from_curve oj64 poly64 (by decide +kernel)
private theorem of64 : Curve.complete f64 705 p64 :=
  oj64
private theorem gf64 : test .full ⟨0,0,4,0⟩ f64 :=
  from_curve of64 poly64 (by decide +kernel)

theorem g64 : ∀ m, allowed m ⟨0,0,4,0⟩ → test m ⟨0,0,4,0⟩ (select m (Scalar.Kind.key ⟨0,0,4,0⟩))
  | .joint, _ => gj64
  | .full, _ => gf64
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
