import T22.RankSecondBank

namespace T22.Rank.Direct.Second
open CAP Curve
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000
set_option Elab.async false

private def p864 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002e01709b45acf20e7e24a9240a2dfc838b9600007fffffffffffffffffffffffffffffffffffff24486abf9195484dac56ee641bbe15bc6ac4400000800000000000000000000000000000000001eaf38d1e2bb4cfeb588b1846650e0c9dc4b0181c95857ffffffffffffffffffffffffffffffffec2436b43060c6e2d0ec83929b9ee50fd84d45177e3b4007ffffffffffffffffffffffffffffffe987ab8c0156c88018da753536f63d64e1411fb6bd8400000800000000000000000000000000005fa4fbb18a4a222624696643b2978a170dde8dd0b65800000007ffffffffffffffffffffffffffe87010a89814f784d0cdfbdc86d58a0e4a48f1d447400000000007fffffffffffffffffffffffbf124d44c55186d16ccdf12dbb5865f5c3ff71874010000000000000⟩
private theorem poly864 : (p864).test ⟨0,6,6,0⟩ 292 = true := by decide +kernel
private def c864 : Splits := [(703,[704, 706, 709, 716, 730, 757, 812, 922])]
private theorem oj864 : Curve.complete j864 704 p864 :=
  standalone (s := c864) (by decide +kernel)
private theorem gj864 : test .joint ⟨0,6,6,0⟩ j864 :=
  from_curve oj864 poly864 (by decide +kernel)
private theorem of864 : Curve.complete f864 704 p864 :=
  oj864
private theorem gf864 : test .full ⟨0,6,6,0⟩ f864 :=
  from_curve of864 poly864 (by decide +kernel)

theorem g864 : ∀ m, allowed m ⟨0,6,6,0⟩ → test m ⟨0,6,6,0⟩ (select m (Scalar.Kind.key ⟨0,6,6,0⟩))
  | .joint, _ => gj864
  | .full, _ => gf864
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p865 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000ef5e80cd34e90dd94aabed4ae0f542bd93200007fffffffffffffffffffffffffffffffffffffc04128285e203550eefea55d693f5c942396c000008000000000000000000000000000000000003f8c34eafac32e4ddb611e610daf5989ec3ab2b431d78000000000000000000000000000000001c8290c2dc353814bf55abe2a027a1aff2c46c5d2a13c007ffffffffffffffffffffffffffffff89bfd7de51275ea522131ae518abbf21a06b0a923f2c0000080000000000000000000000000000dd75a3a7be6b66db969e868de209f8b259f4d9f03cc800000007ffffffffffffffffffffffffff4f0f9dfdfa610b3878a465d0d4303caf6e18509c17c00000000007ffffffffffffffffffffffff09ec3772515fe799238340def022ae1ebffd0826ab0000000000000⟩
private theorem poly865 : (p865).test ⟨0,6,6,1⟩ 292 = true := by decide +kernel
private def c865 : Splits := [(397,[629, 632, 639, 652, 678, 731, 837, 1048])]
private theorem oj865 : Curve.complete j865 398 p865 :=
  standalone (s := c865) (by decide +kernel)
private theorem gj865 : test .joint ⟨0,6,6,1⟩ j865 :=
  from_curve oj865 poly865 (by decide +kernel)
private def cf865 : Patch := ⟨1,164,234,[]⟩
private theorem of865 : Curve.complete f865 165 p865 :=
  transfer_sound (w := cf865) oj865 (by decide +kernel)
private theorem gf865 : test .full ⟨0,6,6,1⟩ f865 :=
  from_curve of865 poly865 (by decide +kernel)

theorem g865 : ∀ m, allowed m ⟨0,6,6,1⟩ → test m ⟨0,6,6,1⟩ (select m (Scalar.Kind.key ⟨0,6,6,1⟩))
  | .joint, _ => gj865
  | .full, _ => gf865
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p866 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002bc1ffb1ae2a7322fddbcfd80a2dfc838b9600007fffffffffffffffffffffffffffffffffffff5d3e8632a32bf797eda0f1cc5bbe15bc6ac44000007fffffffffffffffffffffffffffffffffff9255b063b4de45e7cbbb9dffed0e0c9dc4b0181c9585800000000000000000000000000000000beeb2ddcf8de8999ab1583bd254ee50fd84d45177e3b4007fffffffffffffffffffffffffffffd50f763a9e5956f5eb3982c295d103d64e1411fb6bd840000080000000000000000000000000004d11cda3cec3a46ff634dc10f99a44a170dde8dd0b65800000007fffffffffffffffffffffffffbf1eda34b46314bce030c6708724be20e4a48f1d447400000000007fffffffffffffffffffffffe4a647861932700800834725deb49b55c3ff71874010000000000000⟩
private theorem poly866 : (p866).test ⟨0,6,6,2⟩ 292 = true := by decide +kernel
private def c866 : Splits := []
private theorem oj866 : Curve.complete j866 400 p866 :=
  standalone (s := c866) (by decide +kernel)
private theorem gj866 : test .joint ⟨0,6,6,2⟩ j866 :=
  from_curve oj866 poly866 (by decide +kernel)
private def cf866 : Patch := ⟨1,139,259,[(142,[657, 659, 662, 669, 682, 709, 762, 868, 1081])]⟩
private theorem of866 : Curve.complete f866 143 p866 :=
  transfer_sound (w := cf866) oj866 (by decide +kernel)
private theorem gf866 : test .full ⟨0,6,6,2⟩ f866 :=
  from_curve of866 poly866 (by decide +kernel)

theorem g866 : ∀ m, allowed m ⟨0,6,6,2⟩ → test m ⟨0,6,6,2⟩ (select m (Scalar.Kind.key ⟨0,6,6,2⟩))
  | .joint, _ => gj866
  | .full, _ => gf866
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p867 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002aa2473ce26933ad3db763320a2dfc838b9600007fffffffffffffffffffffffffffffffffffff79b993ec2bf74f3d0e45f3807bbe15bc6ac44000007ffffffffffffffffffffffffffffffffffe6606c206797300e60553e0dcb10e0c9dc4b0181c9585800000000000000000000000000000001284ea9715d1d6af5182a03d26a26e50fd84d45177e3b4007fffffffffffffffffffffffffffffc04af3fb8d7b4c2ce00f707a3701d3d64e1411fb6bd84000008000000000000000000000000000709d8c9829d32596c02bfee758d2aaa170dde8dd0b65800000007fffffffffffffffffffffffff9f6ac6c9c9d3f75f29c2b9c9e68070e0e4a48f1d447400000000007ffffffffffffffffffffffff77044a6c322e4a34a5df221f062b605c3ff71874010000000000000⟩
private theorem poly867 : (p867).test ⟨0,6,6,3⟩ 292 = true := by decide +kernel
private def c867 : Splits := [(442,[709, 711, 714, 720, 733, 758, 808, 908, 1109])]
private theorem oj867 : Curve.complete j867 443 p867 :=
  standalone (s := c867) (by decide +kernel)
private theorem gj867 : test .joint ⟨0,6,6,3⟩ j867 :=
  from_curve oj867 poly867 (by decide +kernel)
private def cf867 : Patch := ⟨1,171,270,[]⟩
private theorem of867 : Curve.complete f867 177 p867 :=
  transfer_sound (w := cf867) oj867 (by decide +kernel)
private theorem gf867 : test .full ⟨0,6,6,3⟩ f867 :=
  from_curve of867 poly867 (by decide +kernel)

theorem g867 : ∀ m, allowed m ⟨0,6,6,3⟩ → test m ⟨0,6,6,3⟩ (select m (Scalar.Kind.key ⟨0,6,6,3⟩))
  | .joint, _ => gj867
  | .full, _ => gf867
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p868 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000dd62f98078d5167d486522eae0f542bd93200007fffffffffffffffffffffffffffffffffffffdcbc35e1e6eb8cf60fa3a711893f5c942396c000007fffffffffffffffffffffffffffffffffff133d468dbf57e94c14f9613dd1af5989ec3ab2b431d780000000000000000000000000000000085e60c57407419702c6a2bf7e4ffa1aff2c46c5d2a13c007fffffffffffffffffffffffffffffe3d77b3ed4346b2146f71f65f2bb8bf21a06b0a923f2c0000080000000000000000000000000003163192ed6f6379483610b3f3d59058b259f4d9f03cc800000007fffffffffffffffffffffffffd53ce674f516f355d11c39b66c9eb68af6e18509c17c00000000008000000000000000000000000368c097cf067314dc12df0a00b04591ebffd0826ab0000000000000⟩
private theorem poly868 : (p868).test ⟨0,6,6,4⟩ 292 = true := by decide +kernel
private def c868 : Splits := [(502,[775, 778, 784, 796, 819, 865, 957, 1142])]
private theorem oj868 : Curve.complete j868 503 p868 :=
  standalone (s := c868) (by decide +kernel)
private theorem gj868 : test .joint ⟨0,6,6,4⟩ j868 :=
  from_curve oj868 poly868 (by decide +kernel)
private def cf868 : Patch := ⟨1,225,276,[]⟩
private theorem of868 : Curve.complete f868 231 p868 :=
  transfer_sound (w := cf868) oj868 (by decide +kernel)
private theorem gf868 : test .full ⟨0,6,6,4⟩ f868 :=
  from_curve of868 poly868 (by decide +kernel)

theorem g868 : ∀ m, allowed m ⟨0,6,6,4⟩ → test m ⟨0,6,6,4⟩ (select m (Scalar.Kind.key ⟨0,6,6,4⟩))
  | .joint, _ => gj868
  | .full, _ => gf868
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p869 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf000080000000000000000000000000000000000000002862d6534ae6b4c1bd6e89e60a2dfc838b9600007fffffffffffffffffffffffffffffffffffffb2afaf5f3d8dfe874f8ff6e8bbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffc0d68e54c029c76e278846696390e0c9dc4b0181c9585800000000000000000000000000000001fb15a09a259b2dabf25303fcf3d6e50fd84d45177e3b4007fffffffffffffffffffffffffffff96c1ef7d6bbf369ac9bb4be9796373d64e1411fb6bd84000008000000000000000000000000000b7b50a80dff227e4541a4494174376a170dde8dd0b65800000007fffffffffffffffffffffffff60029ff3f4b5bca3bce6a07ca537d660e4a48f1d447400000000008000000000000000000000001d043ee81703cdd9de13481a13beeb65c3ff71874010000000000000⟩
private theorem poly869 : (p869).test ⟨0,6,6,5⟩ 292 = true := by decide +kernel
private def c869 : Splits := []
private theorem oj869 : Curve.complete j869 573 p869 :=
  standalone (s := c869) (by decide +kernel)
private theorem gj869 : test .joint ⟨0,6,6,5⟩ j869 :=
  from_curve oj869 poly869 (by decide +kernel)
private def cf869 : Patch := ⟨1,292,279,[(297,[869, 890, 931, 1013, 1177])]⟩
private theorem of869 : Curve.complete f869 298 p869 :=
  transfer_sound (w := cf869) oj869 (by decide +kernel)
private theorem gf869 : test .full ⟨0,6,6,5⟩ f869 :=
  from_curve of869 poly869 (by decide +kernel)

theorem g869 : ∀ m, allowed m ⟨0,6,6,5⟩ → test m ⟨0,6,6,5⟩ (select m (Scalar.Kind.key ⟨0,6,6,5⟩))
  | .joint, _ => gj869
  | .full, _ => gf869
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p870 : Curve.Power := ⟨1844917510681152594485141136350983846256550346752000000,0x800000000000000000000000000000000000000000000030e2cf3e659754bde3bda10edfb96723007ffffffffffffffffffffffffffffffffffffffffffb4ac0ab39a5c601efe3c740ed3dd0d3bf0000800000000000000000000000000000000000000027431dde7f25754bfd4a1d400a2dfc838b9600007fffffffffffffffffffffffffffffffffffffcf2abd18c659562c7034f89cdbbe15bc6ac44000007ffffffffffffffffffffffffffffffffffae119f6eec73131e0b21ca972fd0e0c9dc4b0181c958580000000000000000000000000000000264791c2e89da0f075f67841238aee50fd84d45177e3b4007fffffffffffffffffffffffffffff81fd6d3e5ae12bd1be9139a11a9443d64e1411fb6bd84000008000000000000000000000000000db40c9753b01a90b1e11676a767bdca170dde8dd0b65800000007fffffffffffffffffffffffff404e8c890a269f46067893d604938920e4a48f1d447400000000008000000000000000000000002fce3c08c0f4427527edf316256d0615c3ff71874010000000000000⟩
private theorem poly870 : (p870).test ⟨0,6,6,6⟩ 292 = true := by decide +kernel
private def c870 : Splits := [(88,[413, 462, 510, 534, 546, 552, 555, 557]),(453,[941, 959, 996, 1070, 1217])]
private theorem oj870 : Curve.complete j870 454 p870 :=
  standalone (s := c870) (by decide +kernel)
private theorem gj870 : test .joint ⟨0,6,6,6⟩ j870 :=
  from_curve oj870 poly870 (by decide +kernel)
private def cf870 : Patch := ⟨3,362,90,[]⟩
private theorem of870 : Curve.complete f870 372 p870 :=
  transfer_sound (w := cf870) oj870 (by decide +kernel)
private theorem gf870 : test .full ⟨0,6,6,6⟩ f870 :=
  from_curve of870 poly870 (by decide +kernel)

theorem g870 : ∀ m, allowed m ⟨0,6,6,6⟩ → test m ⟨0,6,6,6⟩ (select m (Scalar.Kind.key ⟨0,6,6,6⟩))
  | .joint, _ => gj870
  | .full, _ => gf870
  | .strong, h => by cases h
  | .weak, h => by cases h.1

private def p871 : Curve.Power := ⟨614972503560384198161713712116994615418850115584000000,0x8000000000000000000000000000000000000000000000104b9a6a21dd1c3f4be9e05a4a932261007ffffffffffffffffffffffffffffffffffffffffffe6e403913374200a54bed15a469f04695000080000000000000000000000000000000000000000cb677233bcc11f21461e588ae0f542bd93200007ffffffffffffffffffffffffffffffffffffff937439b6fb6e49b3048a8c5a93f5c942396c000007ffffffffffffffffffffffffffffffffffde6ee583083eca44a4e91a41a95af5989ec3ab2b431d7800000000000000000000000000000000ef4987eba4b2facb997eac0d29d7a1aff2c46c5d2a13c007fffffffffffffffffffffffffffffcf12f8ffc35660583bcd0d1d93ec5bf21a06b0a923f2c00000800000000000000000000000000054eed8233205b8bb4d582e159c916b8b259f4d9f03cc800000007fffffffffffffffffffffffffb588d30a0a87d5f81aae2d0fcbfa694af6e18509c17c00000000008000000000000000000000001632bdb878f6e7b025ed8a06125e6041ebffd0826ab0000000000000⟩
private theorem poly871 : (p871).test ⟨0,6,6,7⟩ 292 = true := by decide +kernel
private def c871 : Splits := [(53,[479, 553, 590, 609, 618, 623, 625, 626, 627]),(425,[1000, 1001, 1003, 1007, 1015, 1031, 1063, 1127, 1255])]
private theorem oj871 : Curve.complete j871 426 p871 :=
  standalone (s := c871) (by decide +kernel)
private theorem gj871 : test .joint ⟨0,6,6,7⟩ j871 :=
  from_curve oj871 poly871 (by decide +kernel)
private def cf871 : Patch := ⟨69,369,55,[(445,[1008, 1012, 1020, 1036, 1067, 1130, 1255])]⟩
private theorem of871 : Curve.complete f871 446 p871 :=
  transfer_sound (w := cf871) oj871 (by decide +kernel)
private theorem gf871 : test .full ⟨0,6,6,7⟩ f871 :=
  from_curve of871 poly871 (by decide +kernel)

theorem g871 : ∀ m, allowed m ⟨0,6,6,7⟩ → test m ⟨0,6,6,7⟩ (select m (Scalar.Kind.key ⟨0,6,6,7⟩))
  | .joint, _ => gj871
  | .full, _ => gf871
  | .strong, h => by cases h
  | .weak, h => by cases h.1

end T22.Rank.Direct.Second
