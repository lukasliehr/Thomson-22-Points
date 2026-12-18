import T22.RankFixed

namespace T22.Rank.Scalar
noncomputable section
open Thomson22.Scalar
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem bound_0 : fixed.floor ⟨0,0,0,0⟩ (scores ⟨0,0,0,0⟩) :=
  Input.test_sound (q := (901202)) (by decide +kernel) cert_0

theorem bound_1 : fixed.floor ⟨0,0,0,1⟩ (scores ⟨0,0,0,1⟩) :=
  Input.test_sound (q := (766204)) (by decide +kernel) cert_1

theorem bound_2 : fixed.floor ⟨0,0,0,2⟩ (scores ⟨0,0,0,2⟩) :=
  Input.test_sound (q := (519365)) (by decide +kernel) cert_2

theorem bound_3 : fixed.floor ⟨0,0,0,3⟩ (scores ⟨0,0,0,3⟩) :=
  Input.test_sound (q := (304255)) (by decide +kernel) cert_3

theorem bound_4 : fixed.floor ⟨0,0,0,4⟩ (scores ⟨0,0,0,4⟩) :=
  Input.test_sound (q := (89145)) (by decide +kernel) cert_4

theorem bound_16 : fixed.floor ⟨0,0,1,0⟩ (scores ⟨0,0,1,0⟩) :=
  Input.test_sound (q := (478395)) (by decide +kernel) cert_16

theorem bound_17 : fixed.floor ⟨0,0,1,1⟩ (scores ⟨0,0,1,1⟩) :=
  Input.test_sound (q := (702657)) (by decide +kernel) cert_17

theorem bound_18 : fixed.floor ⟨0,0,1,2⟩ (scores ⟨0,0,1,2⟩) :=
  Input.test_sound (q := (502807)) (by decide +kernel) cert_18

theorem bound_19 : fixed.floor ⟨0,0,1,3⟩ (scores ⟨0,0,1,3⟩) :=
  Input.test_sound (q := (287696)) (by decide +kernel) cert_19

theorem bound_20 : fixed.floor ⟨0,0,1,4⟩ (scores ⟨0,0,1,4⟩) :=
  Input.test_sound (q := (72586)) (by decide +kernel) cert_20

theorem bound_32 : fixed.floor ⟨0,0,2,0⟩ (scores ⟨0,0,2,0⟩) :=
  Input.test_sound (q := (-82312)) (by decide +kernel) cert_32

theorem bound_33 : fixed.floor ⟨0,0,2,1⟩ (scores ⟨0,0,2,1⟩) :=
  Input.test_sound (q := (525865)) (by decide +kernel) cert_33

theorem bound_34 : fixed.floor ⟨0,0,2,2⟩ (scores ⟨0,0,2,2⟩) :=
  Input.test_sound (q := (495389)) (by decide +kernel) cert_34

theorem bound_35 : fixed.floor ⟨0,0,2,3⟩ (scores ⟨0,0,2,3⟩) :=
  Input.test_sound (q := (313315)) (by decide +kernel) cert_35

theorem bound_36 : fixed.floor ⟨0,0,2,4⟩ (scores ⟨0,0,2,4⟩) :=
  Input.test_sound (q := (98204)) (by decide +kernel) cert_36

theorem bound_48 : fixed.floor ⟨0,0,3,0⟩ (scores ⟨0,0,3,0⟩) :=
  Input.test_sound (q := (-632873)) (by decide +kernel) cert_48

theorem bound_49 : fixed.floor ⟨0,0,3,1⟩ (scores ⟨0,0,3,1⟩) :=
  Input.test_sound (q := (286516)) (by decide +kernel) cert_49

theorem bound_50 : fixed.floor ⟨0,0,3,2⟩ (scores ⟨0,0,3,2⟩) :=
  Input.test_sound (q := (415142)) (by decide +kernel) cert_50

theorem bound_51 : fixed.floor ⟨0,0,3,3⟩ (scores ⟨0,0,3,3⟩) :=
  Input.test_sound (q := (323087)) (by decide +kernel) cert_51

theorem bound_52 : fixed.floor ⟨0,0,3,4⟩ (scores ⟨0,0,3,4⟩) :=
  Input.test_sound (q := (110180)) (by decide +kernel) cert_52

theorem bound_64 : fixed.floor ⟨0,0,4,0⟩ (scores ⟨0,0,4,0⟩) :=
  Input.test_sound (q := (-1272211)) (by decide +kernel) cert_64

theorem bound_65 : fixed.floor ⟨0,0,4,1⟩ (scores ⟨0,0,4,1⟩) :=
  Input.test_sound (q := (-172282)) (by decide +kernel) cert_65

theorem bound_66 : fixed.floor ⟨0,0,4,2⟩ (scores ⟨0,0,4,2⟩) :=
  Input.test_sound (q := (208399)) (by decide +kernel) cert_66

theorem bound_67 : fixed.floor ⟨0,0,4,3⟩ (scores ⟨0,0,4,3⟩) :=
  Input.test_sound (q := (220660)) (by decide +kernel) cert_67

theorem bound_68 : fixed.floor ⟨0,0,4,4⟩ (scores ⟨0,0,4,4⟩) :=
  Input.test_sound (q := (122530)) (by decide +kernel) cert_68

theorem bound_80 : fixed.floor ⟨0,0,5,0⟩ (scores ⟨0,0,5,0⟩) :=
  Input.test_sound (q := (-1659663)) (by decide +kernel) cert_80

theorem bound_81 : fixed.floor ⟨0,0,5,1⟩ (scores ⟨0,0,5,1⟩) :=
  Input.test_sound (q := (-507105)) (by decide +kernel) cert_81

theorem bound_82 : fixed.floor ⟨0,0,5,2⟩ (scores ⟨0,0,5,2⟩) :=
  Input.test_sound (q := (111139)) (by decide +kernel) cert_82

theorem bound_83 : fixed.floor ⟨0,0,5,3⟩ (scores ⟨0,0,5,3⟩) :=
  Input.test_sound (q := (237381)) (by decide +kernel) cert_83

theorem bound_84 : fixed.floor ⟨0,0,5,4⟩ (scores ⟨0,0,5,4⟩) :=
  Input.test_sound (q := (149544)) (by decide +kernel) cert_84

theorem bound_96 : fixed.floor ⟨0,0,6,0⟩ (scores ⟨0,0,6,0⟩) :=
  Input.test_sound (q := (-3903100)) (by decide +kernel) cert_96

theorem bound_97 : fixed.floor ⟨0,0,6,1⟩ (scores ⟨0,0,6,1⟩) :=
  Input.test_sound (q := (-2591175)) (by decide +kernel) cert_97

theorem bound_98 : fixed.floor ⟨0,0,6,2⟩ (scores ⟨0,0,6,2⟩) :=
  Input.test_sound (q := (-1340411)) (by decide +kernel) cert_98

theorem bound_99 : fixed.floor ⟨0,0,6,3⟩ (scores ⟨0,0,6,3⟩) :=
  Input.test_sound (q := (-314454)) (by decide +kernel) cert_99

theorem bound_100 : fixed.floor ⟨0,0,6,4⟩ (scores ⟨0,0,6,4⟩) :=
  Input.test_sound (q := (243197)) (by decide +kernel) cert_100

theorem bound_144 : fixed.floor ⟨0,1,1,0⟩ (scores ⟨0,1,1,0⟩) :=
  Input.test_sound (q := (-17260)) (by decide +kernel) cert_144

theorem bound_145 : fixed.floor ⟨0,1,1,1⟩ (scores ⟨0,1,1,1⟩) :=
  Input.test_sound (q := (466048)) (by decide +kernel) cert_145

theorem bound_146 : fixed.floor ⟨0,1,1,2⟩ (scores ⟨0,1,1,2⟩) :=
  Input.test_sound (q := (423116)) (by decide +kernel) cert_146

theorem bound_147 : fixed.floor ⟨0,1,1,3⟩ (scores ⟨0,1,1,3⟩) :=
  Input.test_sound (q := (278602)) (by decide +kernel) cert_147

theorem bound_148 : fixed.floor ⟨0,1,1,4⟩ (scores ⟨0,1,1,4⟩) :=
  Input.test_sound (q := (63492)) (by decide +kernel) cert_148

theorem bound_149 : fixed.floor ⟨0,1,1,5⟩ (scores ⟨0,1,1,5⟩) :=
  Input.test_sound (q := (-151619)) (by decide +kernel) cert_149

theorem bound_160 : fixed.floor ⟨0,1,2,0⟩ (scores ⟨0,1,2,0⟩) :=
  Input.test_sound (q := (-591973)) (by decide +kernel) cert_160

theorem bound_161 : fixed.floor ⟨0,1,2,1⟩ (scores ⟨0,1,2,1⟩) :=
  Input.test_sound (q := (239451)) (by decide +kernel) cert_161

theorem bound_162 : fixed.floor ⟨0,1,2,2⟩ (scores ⟨0,1,2,2⟩) :=
  Input.test_sound (q := (312637)) (by decide +kernel) cert_162

theorem bound_163 : fixed.floor ⟨0,1,2,3⟩ (scores ⟨0,1,2,3⟩) :=
  Input.test_sound (q := (220122)) (by decide +kernel) cert_163

theorem bound_164 : fixed.floor ⟨0,1,2,4⟩ (scores ⟨0,1,2,4⟩) :=
  Input.test_sound (q := (78203)) (by decide +kernel) cert_164

theorem bound_165 : fixed.floor ⟨0,1,2,5⟩ (scores ⟨0,1,2,5⟩) :=
  Input.test_sound (q := (-118978)) (by decide +kernel) cert_165

theorem bound_176 : fixed.floor ⟨0,1,3,0⟩ (scores ⟨0,1,3,0⟩) :=
  Input.test_sound (q := (-1145532)) (by decide +kernel) cert_176

theorem bound_177 : fixed.floor ⟨0,1,3,1⟩ (scores ⟨0,1,3,1⟩) :=
  Input.test_sound (q := (-89508)) (by decide +kernel) cert_177

theorem bound_178 : fixed.floor ⟨0,1,3,2⟩ (scores ⟨0,1,3,2⟩) :=
  Input.test_sound (q := (196933)) (by decide +kernel) cert_178

theorem bound_179 : fixed.floor ⟨0,1,3,3⟩ (scores ⟨0,1,3,3⟩) :=
  Input.test_sound (q := (169439)) (by decide +kernel) cert_179

theorem bound_180 : fixed.floor ⟨0,1,3,4⟩ (scores ⟨0,1,3,4⟩) :=
  Input.test_sound (q := (54563)) (by decide +kernel) cert_180

theorem bound_181 : fixed.floor ⟨0,1,3,5⟩ (scores ⟨0,1,3,5⟩) :=
  Input.test_sound (q := (-102513)) (by decide +kernel) cert_181

theorem bound_192 : fixed.floor ⟨0,1,4,0⟩ (scores ⟨0,1,4,0⟩) :=
  Input.test_sound (q := (-1789257)) (by decide +kernel) cert_192

theorem bound_193 : fixed.floor ⟨0,1,4,1⟩ (scores ⟨0,1,4,1⟩) :=
  Input.test_sound (q := (-616947)) (by decide +kernel) cert_193

theorem bound_194 : fixed.floor ⟨0,1,4,2⟩ (scores ⟨0,1,4,2⟩) :=
  Input.test_sound (q := (-59806)) (by decide +kernel) cert_194

theorem bound_195 : fixed.floor ⟨0,1,4,3⟩ (scores ⟨0,1,4,3⟩) :=
  Input.test_sound (q := (35562)) (by decide +kernel) cert_195

theorem bound_196 : fixed.floor ⟨0,1,4,4⟩ (scores ⟨0,1,4,4⟩) :=
  Input.test_sound (q := (-20353)) (by decide +kernel) cert_196

theorem bound_197 : fixed.floor ⟨0,1,4,5⟩ (scores ⟨0,1,4,5⟩) :=
  Input.test_sound (q := (-133688)) (by decide +kernel) cert_197

theorem bound_208 : fixed.floor ⟨0,1,5,0⟩ (scores ⟨0,1,5,0⟩) :=
  Input.test_sound (q := (-2183253)) (by decide +kernel) cert_208

theorem bound_209 : fixed.floor ⟨0,1,5,1⟩ (scores ⟨0,1,5,1⟩) :=
  Input.test_sound (q := (-989764)) (by decide +kernel) cert_209

theorem bound_210 : fixed.floor ⟨0,1,5,2⟩ (scores ⟨0,1,5,2⟩) :=
  Input.test_sound (q := (-223176)) (by decide +kernel) cert_210

theorem bound_211 : fixed.floor ⟨0,1,5,3⟩ (scores ⟨0,1,5,3⟩) :=
  Input.test_sound (q := (24483)) (by decide +kernel) cert_211

theorem bound_212 : fixed.floor ⟨0,1,5,4⟩ (scores ⟨0,1,5,4⟩) :=
  Input.test_sound (q := (16650)) (by decide +kernel) cert_212

theorem bound_213 : fixed.floor ⟨0,1,5,5⟩ (scores ⟨0,1,5,5⟩) :=
  Input.test_sound (q := (-83615)) (by decide +kernel) cert_213

theorem bound_224 : fixed.floor ⟨0,1,6,0⟩ (scores ⟨0,1,6,0⟩) :=
  Input.test_sound (q := (-4419777)) (by decide +kernel) cert_224

theorem bound_225 : fixed.floor ⟨0,1,6,1⟩ (scores ⟨0,1,6,1⟩) :=
  Input.test_sound (q := (-3107582)) (by decide +kernel) cert_225

theorem bound_226 : fixed.floor ⟨0,1,6,2⟩ (scores ⟨0,1,6,2⟩) :=
  Input.test_sound (q := (-1854712)) (by decide +kernel) cert_226

theorem bound_227 : fixed.floor ⟨0,1,6,3⟩ (scores ⟨0,1,6,3⟩) :=
  Input.test_sound (q := (-754461)) (by decide +kernel) cert_227

theorem bound_228 : fixed.floor ⟨0,1,6,4⟩ (scores ⟨0,1,6,4⟩) :=
  Input.test_sound (q := (-109167)) (by decide +kernel) cert_228

theorem bound_229 : fixed.floor ⟨0,1,6,5⟩ (scores ⟨0,1,6,5⟩) :=
  Input.test_sound (q := (239917)) (by decide +kernel) cert_229

theorem bound_288 : fixed.floor ⟨0,2,2,0⟩ (scores ⟨0,2,2,0⟩) :=
  Input.test_sound (q := (-1174427)) (by decide +kernel) cert_288

theorem bound_289 : fixed.floor ⟨0,2,2,1⟩ (scores ⟨0,2,2,1⟩) :=
  Input.test_sound (q := (-94020)) (by decide +kernel) cert_289

theorem bound_290 : fixed.floor ⟨0,2,2,2⟩ (scores ⟨0,2,2,2⟩) :=
  Input.test_sound (q := (168925)) (by decide +kernel) cert_290

theorem bound_291 : fixed.floor ⟨0,2,2,3⟩ (scores ⟨0,2,2,3⟩) :=
  Input.test_sound (q := (137594)) (by decide +kernel) cert_291

theorem bound_292 : fixed.floor ⟨0,2,2,4⟩ (scores ⟨0,2,2,4⟩) :=
  Input.test_sound (q := (25543)) (by decide +kernel) cert_292

theorem bound_293 : fixed.floor ⟨0,2,2,5⟩ (scores ⟨0,2,2,5⟩) :=
  Input.test_sound (q := (-117141)) (by decide +kernel) cert_293

theorem bound_294 : fixed.floor ⟨0,2,2,6⟩ (scores ⟨0,2,2,6⟩) :=
  Input.test_sound (q := (-295209)) (by decide +kernel) cert_294

theorem bound_304 : fixed.floor ⟨0,2,3,0⟩ (scores ⟨0,2,3,0⟩) :=
  Input.test_sound (q := (-1731860)) (by decide +kernel) cert_304

theorem bound_305 : fixed.floor ⟨0,2,3,1⟩ (scores ⟨0,2,3,1⟩) :=
  Input.test_sound (q := (-550917)) (by decide +kernel) cert_305

theorem bound_306 : fixed.floor ⟨0,2,3,2⟩ (scores ⟨0,2,3,2⟩) :=
  Input.test_sound (q := (-1457)) (by decide +kernel) cert_306

theorem bound_307 : fixed.floor ⟨0,2,3,3⟩ (scores ⟨0,2,3,3⟩) :=
  Input.test_sound (q := (63632)) (by decide +kernel) cert_307

theorem bound_308 : fixed.floor ⟨0,2,3,4⟩ (scores ⟨0,2,3,4⟩) :=
  Input.test_sound (q := (-9825)) (by decide +kernel) cert_308

theorem bound_309 : fixed.floor ⟨0,2,3,5⟩ (scores ⟨0,2,3,5⟩) :=
  Input.test_sound (q := (-134010)) (by decide +kernel) cert_309

theorem bound_310 : fixed.floor ⟨0,2,3,6⟩ (scores ⟨0,2,3,6⟩) :=
  Input.test_sound (q := (-280194)) (by decide +kernel) cert_310

theorem bound_320 : fixed.floor ⟨0,2,4,0⟩ (scores ⟨0,2,4,0⟩) :=
  Input.test_sound (q := (-2379007)) (by decide +kernel) cert_320

theorem bound_321 : fixed.floor ⟨0,2,4,1⟩ (scores ⟨0,2,4,1⟩) :=
  Input.test_sound (q := (-1148852)) (by decide +kernel) cert_321

theorem bound_322 : fixed.floor ⟨0,2,4,2⟩ (scores ⟨0,2,4,2⟩) :=
  Input.test_sound (q := (-344364)) (by decide +kernel) cert_322

theorem bound_323 : fixed.floor ⟨0,2,4,3⟩ (scores ⟨0,2,4,3⟩) :=
  Input.test_sound (q := (-109524)) (by decide +kernel) cert_323

theorem bound_324 : fixed.floor ⟨0,2,4,4⟩ (scores ⟨0,2,4,4⟩) :=
  Input.test_sound (q := (-107568)) (by decide +kernel) cert_324

theorem bound_325 : fixed.floor ⟨0,2,4,5⟩ (scores ⟨0,2,4,5⟩) :=
  Input.test_sound (q := (-190476)) (by decide +kernel) cert_325

theorem bound_326 : fixed.floor ⟨0,2,4,6⟩ (scores ⟨0,2,4,6⟩) :=
  Input.test_sound (q := (-311467)) (by decide +kernel) cert_326

theorem bound_336 : fixed.floor ⟨0,2,5,0⟩ (scores ⟨0,2,5,0⟩) :=
  Input.test_sound (q := (-2776848)) (by decide +kernel) cert_336

theorem bound_337 : fixed.floor ⟨0,2,5,1⟩ (scores ⟨0,2,5,1⟩) :=
  Input.test_sound (q := (-1547224)) (by decide +kernel) cert_337

theorem bound_338 : fixed.floor ⟨0,2,5,2⟩ (scores ⟨0,2,5,2⟩) :=
  Input.test_sound (q := (-600158)) (by decide +kernel) cert_338

theorem bound_339 : fixed.floor ⟨0,2,5,3⟩ (scores ⟨0,2,5,3⟩) :=
  Input.test_sound (q := (-170987)) (by decide +kernel) cert_339

theorem bound_340 : fixed.floor ⟨0,2,5,4⟩ (scores ⟨0,2,5,4⟩) :=
  Input.test_sound (q := (-87352)) (by decide +kernel) cert_340

theorem bound_341 : fixed.floor ⟨0,2,5,5⟩ (scores ⟨0,2,5,5⟩) :=
  Input.test_sound (q := (-143669)) (by decide +kernel) cert_341

theorem bound_342 : fixed.floor ⟨0,2,5,6⟩ (scores ⟨0,2,5,6⟩) :=
  Input.test_sound (q := (-256373)) (by decide +kernel) cert_342

theorem bound_352 : fixed.floor ⟨0,2,6,0⟩ (scores ⟨0,2,6,0⟩) :=
  Input.test_sound (q := (-5007388)) (by decide +kernel) cert_352

theorem bound_353 : fixed.floor ⟨0,2,6,1⟩ (scores ⟨0,2,6,1⟩) :=
  Input.test_sound (q := (-3694344)) (by decide +kernel) cert_353

theorem bound_354 : fixed.floor ⟨0,2,6,2⟩ (scores ⟨0,2,6,2⟩) :=
  Input.test_sound (q := (-2437489)) (by decide +kernel) cert_354

theorem bound_355 : fixed.floor ⟨0,2,6,3⟩ (scores ⟨0,2,6,3⟩) :=
  Input.test_sound (q := (-1254676)) (by decide +kernel) cert_355

theorem bound_356 : fixed.floor ⟨0,2,6,4⟩ (scores ⟨0,2,6,4⟩) :=
  Input.test_sound (q := (-471183)) (by decide +kernel) cert_356

theorem bound_357 : fixed.floor ⟨0,2,6,5⟩ (scores ⟨0,2,6,5⟩) :=
  Input.test_sound (q := (-23763)) (by decide +kernel) cert_357

theorem bound_358 : fixed.floor ⟨0,2,6,6⟩ (scores ⟨0,2,6,6⟩) :=
  Input.test_sound (q := (208347)) (by decide +kernel) cert_358

theorem bound_432 : fixed.floor ⟨0,3,3,0⟩ (scores ⟨0,3,3,0⟩) :=
  Input.test_sound (q := (-2293334)) (by decide +kernel) cert_432

theorem bound_433 : fixed.floor ⟨0,3,3,1⟩ (scores ⟨0,3,3,1⟩) :=
  Input.test_sound (q := (-1067462)) (by decide +kernel) cert_433

theorem bound_434 : fixed.floor ⟨0,3,3,2⟩ (scores ⟨0,3,3,2⟩) :=
  Input.test_sound (q := (-269489)) (by decide +kernel) cert_434

theorem bound_435 : fixed.floor ⟨0,3,3,3⟩ (scores ⟨0,3,3,3⟩) :=
  Input.test_sound (q := (-45773)) (by decide +kernel) cert_435

theorem bound_436 : fixed.floor ⟨0,3,3,4⟩ (scores ⟨0,3,3,4⟩) :=
  Input.test_sound (q := (-61327)) (by decide +kernel) cert_436

theorem bound_437 : fixed.floor ⟨0,3,3,5⟩ (scores ⟨0,3,3,5⟩) :=
  Input.test_sound (q := (-158396)) (by decide +kernel) cert_437

theorem bound_438 : fixed.floor ⟨0,3,3,6⟩ (scores ⟨0,3,3,6⟩) :=
  Input.test_sound (q := (-290319)) (by decide +kernel) cert_438

theorem bound_439 : fixed.floor ⟨0,3,3,7⟩ (scores ⟨0,3,3,7⟩) :=
  Input.test_sound (q := (-466305)) (by decide +kernel) cert_439

theorem bound_448 : fixed.floor ⟨0,3,4,0⟩ (scores ⟨0,3,4,0⟩) :=
  Input.test_sound (q := (-2946013)) (by decide +kernel) cert_448

theorem bound_449 : fixed.floor ⟨0,3,4,1⟩ (scores ⟨0,3,4,1⟩) :=
  Input.test_sound (q := (-1690165)) (by decide +kernel) cert_449

theorem bound_450 : fixed.floor ⟨0,3,4,2⟩ (scores ⟨0,3,4,2⟩) :=
  Input.test_sound (q := (-714128)) (by decide +kernel) cert_450

theorem bound_451 : fixed.floor ⟨0,3,4,3⟩ (scores ⟨0,3,4,3⟩) :=
  Input.test_sound (q := (-280892)) (by decide +kernel) cert_451

theorem bound_452 : fixed.floor ⟨0,3,4,4⟩ (scores ⟨0,3,4,4⟩) :=
  Input.test_sound (q := (-190058)) (by decide +kernel) cert_452

theorem bound_453 : fixed.floor ⟨0,3,4,5⟩ (scores ⟨0,3,4,5⟩) :=
  Input.test_sound (q := (-233018)) (by decide +kernel) cert_453

theorem bound_454 : fixed.floor ⟨0,3,4,6⟩ (scores ⟨0,3,4,6⟩) :=
  Input.test_sound (q := (-332786)) (by decide +kernel) cert_454

theorem bound_455 : fixed.floor ⟨0,3,4,7⟩ (scores ⟨0,3,4,7⟩) :=
  Input.test_sound (q := (-460667)) (by decide +kernel) cert_455

theorem bound_464 : fixed.floor ⟨0,3,5,0⟩ (scores ⟨0,3,5,0⟩) :=
  Input.test_sound (q := (-3346666)) (by decide +kernel) cert_464

theorem bound_465 : fixed.floor ⟨0,3,5,1⟩ (scores ⟨0,3,5,1⟩) :=
  Input.test_sound (q := (-2095349)) (by decide +kernel) cert_465

theorem bound_466 : fixed.floor ⟨0,3,5,2⟩ (scores ⟨0,3,5,2⟩) :=
  Input.test_sound (q := (-1040505)) (by decide +kernel) cert_466

theorem bound_467 : fixed.floor ⟨0,3,5,3⟩ (scores ⟨0,3,5,3⟩) :=
  Input.test_sound (q := (-421267)) (by decide +kernel) cert_467

theorem bound_468 : fixed.floor ⟨0,3,5,4⟩ (scores ⟨0,3,5,4⟩) :=
  Input.test_sound (q := (-201708)) (by decide +kernel) cert_468

theorem bound_469 : fixed.floor ⟨0,3,5,5⟩ (scores ⟨0,3,5,5⟩) :=
  Input.test_sound (q := (-196761)) (by decide +kernel) cert_469

theorem bound_470 : fixed.floor ⟨0,3,5,6⟩ (scores ⟨0,3,5,6⟩) :=
  Input.test_sound (q := (-279661)) (by decide +kernel) cert_470

theorem bound_471 : fixed.floor ⟨0,3,5,7⟩ (scores ⟨0,3,5,7⟩) :=
  Input.test_sound (q := (-402060)) (by decide +kernel) cert_471

theorem bound_480 : fixed.floor ⟨0,3,6,0⟩ (scores ⟨0,3,6,0⟩) :=
  Input.test_sound (q := (-5572906)) (by decide +kernel) cert_480

theorem bound_481 : fixed.floor ⟨0,3,6,1⟩ (scores ⟨0,3,6,1⟩) :=
  Input.test_sound (q := (-4254701)) (by decide +kernel) cert_481

theorem bound_482 : fixed.floor ⟨0,3,6,2⟩ (scores ⟨0,3,6,2⟩) :=
  Input.test_sound (q := (-2993699)) (by decide +kernel) cert_482

theorem bound_483 : fixed.floor ⟨0,3,6,3⟩ (scores ⟨0,3,6,3⟩) :=
  Input.test_sound (q := (-1780293)) (by decide +kernel) cert_483

theorem bound_484 : fixed.floor ⟨0,3,6,4⟩ (scores ⟨0,3,6,4⟩) :=
  Input.test_sound (q := (-869700)) (by decide +kernel) cert_484

theorem bound_485 : fixed.floor ⟨0,3,6,5⟩ (scores ⟨0,3,6,5⟩) :=
  Input.test_sound (q := (-310527)) (by decide +kernel) cert_485

theorem bound_486 : fixed.floor ⟨0,3,6,6⟩ (scores ⟨0,3,6,6⟩) :=
  Input.test_sound (q := (8127)) (by decide +kernel) cert_486

theorem bound_487 : fixed.floor ⟨0,3,6,7⟩ (scores ⟨0,3,6,7⟩) :=
  Input.test_sound (q := (164232)) (by decide +kernel) cert_487

theorem bound_576 : fixed.floor ⟨0,4,4,0⟩ (scores ⟨0,4,4,0⟩) :=
  Input.test_sound (q := (-3605663)) (by decide +kernel) cert_576

theorem bound_577 : fixed.floor ⟨0,4,4,1⟩ (scores ⟨0,4,4,1⟩) :=
  Input.test_sound (q := (-2326244)) (by decide +kernel) cert_577

theorem bound_578 : fixed.floor ⟨0,4,4,2⟩ (scores ⟨0,4,4,2⟩) :=
  Input.test_sound (q := (-1229253)) (by decide +kernel) cert_578

theorem bound_579 : fixed.floor ⟨0,4,4,3⟩ (scores ⟨0,4,4,3⟩) :=
  Input.test_sound (q := (-597587)) (by decide +kernel) cert_579

theorem bound_580 : fixed.floor ⟨0,4,4,4⟩ (scores ⟨0,4,4,4⟩) :=
  Input.test_sound (q := (-368015)) (by decide +kernel) cert_580

theorem bound_581 : fixed.floor ⟨0,4,4,5⟩ (scores ⟨0,4,4,5⟩) :=
  Input.test_sound (q := (-339662)) (by decide +kernel) cert_581

theorem bound_582 : fixed.floor ⟨0,4,4,6⟩ (scores ⟨0,4,4,6⟩) :=
  Input.test_sound (q := (-398554)) (by decide +kernel) cert_582

theorem bound_583 : fixed.floor ⟨0,4,4,7⟩ (scores ⟨0,4,4,7⟩) :=
  Input.test_sound (q := (-500402)) (by decide +kernel) cert_583

theorem bound_584 : fixed.floor ⟨0,4,4,8⟩ (scores ⟨0,4,4,8⟩) :=
  Input.test_sound (q := (-625810)) (by decide +kernel) cert_584

theorem bound_592 : fixed.floor ⟨0,4,5,0⟩ (scores ⟨0,4,5,0⟩) :=
  Input.test_sound (q := (-4010500)) (by decide +kernel) cert_592

theorem bound_593 : fixed.floor ⟨0,4,5,1⟩ (scores ⟨0,4,5,1⟩) :=
  Input.test_sound (q := (-2737442)) (by decide +kernel) cert_593

theorem bound_594 : fixed.floor ⟨0,4,5,2⟩ (scores ⟨0,4,5,2⟩) :=
  Input.test_sound (q := (-1601701)) (by decide +kernel) cert_594

theorem bound_595 : fixed.floor ⟨0,4,5,3⟩ (scores ⟨0,4,5,3⟩) :=
  Input.test_sound (q := (-820414)) (by decide +kernel) cert_595

theorem bound_596 : fixed.floor ⟨0,4,5,4⟩ (scores ⟨0,4,5,4⟩) :=
  Input.test_sound (q := (-437218)) (by decide +kernel) cert_596

theorem bound_597 : fixed.floor ⟨0,4,5,5⟩ (scores ⟨0,4,5,5⟩) :=
  Input.test_sound (q := (-329164)) (by decide +kernel) cert_597

theorem bound_598 : fixed.floor ⟨0,4,5,6⟩ (scores ⟨0,4,5,6⟩) :=
  Input.test_sound (q := (-355945)) (by decide +kernel) cert_598

theorem bound_599 : fixed.floor ⟨0,4,5,7⟩ (scores ⟨0,4,5,7⟩) :=
  Input.test_sound (q := (-444538)) (by decide +kernel) cert_599

theorem bound_600 : fixed.floor ⟨0,4,5,8⟩ (scores ⟨0,4,5,8⟩) :=
  Input.test_sound (q := (-564639)) (by decide +kernel) cert_600

theorem bound_608 : fixed.floor ⟨0,4,6,0⟩ (scores ⟨0,4,6,0⟩) :=
  Input.test_sound (q := (-6230512)) (by decide +kernel) cert_608

theorem bound_609 : fixed.floor ⟨0,4,6,1⟩ (scores ⟨0,4,6,1⟩) :=
  Input.test_sound (q := (-4906493)) (by decide +kernel) cert_609

theorem bound_610 : fixed.floor ⟨0,4,6,2⟩ (scores ⟨0,4,6,2⟩) :=
  Input.test_sound (q := (-3640505)) (by decide +kernel) cert_610

theorem bound_611 : fixed.floor ⟨0,4,6,3⟩ (scores ⟨0,4,6,3⟩) :=
  Input.test_sound (q := (-2411158)) (by decide +kernel) cert_611

theorem bound_612 : fixed.floor ⟨0,4,6,4⟩ (scores ⟨0,4,6,4⟩) :=
  Input.test_sound (q := (-1380899)) (by decide +kernel) cert_612

theorem bound_613 : fixed.floor ⟨0,4,6,5⟩ (scores ⟨0,4,6,5⟩) :=
  Input.test_sound (q := (-710517)) (by decide +kernel) cert_613

theorem bound_614 : fixed.floor ⟨0,4,6,6⟩ (scores ⟨0,4,6,6⟩) :=
  Input.test_sound (q := (-297348)) (by decide +kernel) cert_614

theorem bound_615 : fixed.floor ⟨0,4,6,7⟩ (scores ⟨0,4,6,7⟩) :=
  Input.test_sound (q := (-66765)) (by decide +kernel) cert_615

theorem bound_616 : fixed.floor ⟨0,4,6,8⟩ (scores ⟨0,4,6,8⟩) :=
  Input.test_sound (q := (39542)) (by decide +kernel) cert_616

theorem bound_720 : fixed.floor ⟨0,5,5,0⟩ (scores ⟨0,5,5,0⟩) :=
  Input.test_sound (q := (-4408031)) (by decide +kernel) cert_720

theorem bound_721 : fixed.floor ⟨0,5,5,1⟩ (scores ⟨0,5,5,1⟩) :=
  Input.test_sound (q := (-3145532)) (by decide +kernel) cert_721

theorem bound_722 : fixed.floor ⟨0,5,5,2⟩ (scores ⟨0,5,5,2⟩) :=
  Input.test_sound (q := (-1989898)) (by decide +kernel) cert_722

theorem bound_723 : fixed.floor ⟨0,5,5,3⟩ (scores ⟨0,5,5,3⟩) :=
  Input.test_sound (q := (-1103184)) (by decide +kernel) cert_723

theorem bound_724 : fixed.floor ⟨0,5,5,4⟩ (scores ⟨0,5,5,4⟩) :=
  Input.test_sound (q := (-572436)) (by decide +kernel) cert_724

theorem bound_725 : fixed.floor ⟨0,5,5,5⟩ (scores ⟨0,5,5,5⟩) :=
  Input.test_sound (q := (-349792)) (by decide +kernel) cert_725

theorem bound_726 : fixed.floor ⟨0,5,5,6⟩ (scores ⟨0,5,5,6⟩) :=
  Input.test_sound (q := (-324110)) (by decide +kernel) cert_726

theorem bound_727 : fixed.floor ⟨0,5,5,7⟩ (scores ⟨0,5,5,7⟩) :=
  Input.test_sound (q := (-392191)) (by decide +kernel) cert_727

theorem bound_728 : fixed.floor ⟨0,5,5,8⟩ (scores ⟨0,5,5,8⟩) :=
  Input.test_sound (q := (-534299)) (by decide +kernel) cert_728

theorem bound_729 : fixed.floor ⟨0,5,5,9⟩ (scores ⟨0,5,5,9⟩) :=
  Input.test_sound (q := (-749409)) (by decide +kernel) cert_729

theorem bound_736 : fixed.floor ⟨0,5,6,0⟩ (scores ⟨0,5,6,0⟩) :=
  Input.test_sound (q := (-6628246)) (by decide +kernel) cert_736

theorem bound_737 : fixed.floor ⟨0,5,6,1⟩ (scores ⟨0,5,6,1⟩) :=
  Input.test_sound (q := (-5307698)) (by decide +kernel) cert_737

theorem bound_738 : fixed.floor ⟨0,5,6,2⟩ (scores ⟨0,5,6,2⟩) :=
  Input.test_sound (q := (-4043581)) (by decide +kernel) cert_738

theorem bound_739 : fixed.floor ⟨0,5,6,3⟩ (scores ⟨0,5,6,3⟩) :=
  Input.test_sound (q := (-2815073)) (by decide +kernel) cert_739

theorem bound_740 : fixed.floor ⟨0,5,6,4⟩ (scores ⟨0,5,6,4⟩) :=
  Input.test_sound (q := (-1731552)) (by decide +kernel) cert_740

theorem bound_741 : fixed.floor ⟨0,5,6,5⟩ (scores ⟨0,5,6,5⟩) :=
  Input.test_sound (q := (-966437)) (by decide +kernel) cert_741

theorem bound_742 : fixed.floor ⟨0,5,6,6⟩ (scores ⟨0,5,6,6⟩) :=
  Input.test_sound (q := (-460759)) (by decide +kernel) cert_742

theorem bound_743 : fixed.floor ⟨0,5,6,7⟩ (scores ⟨0,5,6,7⟩) :=
  Input.test_sound (q := (-153560)) (by decide +kernel) cert_743

theorem bound_744 : fixed.floor ⟨0,5,6,8⟩ (scores ⟨0,5,6,8⟩) :=
  Input.test_sound (q := (7648)) (by decide +kernel) cert_744

theorem bound_745 : fixed.floor ⟨0,5,6,9⟩ (scores ⟨0,5,6,9⟩) :=
  Input.test_sound (q := (68012)) (by decide +kernel) cert_745

theorem bound_864 : fixed.floor ⟨0,6,6,0⟩ (scores ⟨0,6,6,0⟩) :=
  Input.test_sound (q := (-8853447)) (by decide +kernel) cert_864

theorem bound_865 : fixed.floor ⟨0,6,6,1⟩ (scores ⟨0,6,6,1⟩) :=
  Input.test_sound (q := (-7510765)) (by decide +kernel) cert_865

theorem bound_866 : fixed.floor ⟨0,6,6,2⟩ (scores ⟨0,6,6,2⟩) :=
  Input.test_sound (q := (-6220895)) (by decide +kernel) cert_866

theorem bound_867 : fixed.floor ⟨0,6,6,3⟩ (scores ⟨0,6,6,3⟩) :=
  Input.test_sound (q := (-4954777)) (by decide +kernel) cert_867

theorem bound_868 : fixed.floor ⟨0,6,6,4⟩ (scores ⟨0,6,6,4⟩) :=
  Input.test_sound (q := (-3708981)) (by decide +kernel) cert_868

theorem bound_869 : fixed.floor ⟨0,6,6,5⟩ (scores ⟨0,6,6,5⟩) :=
  Input.test_sound (q := (-2494874)) (by decide +kernel) cert_869

theorem bound_870 : fixed.floor ⟨0,6,6,6⟩ (scores ⟨0,6,6,6⟩) :=
  Input.test_sound (q := (-1530858)) (by decide +kernel) cert_870

theorem bound_871 : fixed.floor ⟨0,6,6,7⟩ (scores ⟨0,6,6,7⟩) :=
  Input.test_sound (q := (-844858)) (by decide +kernel) cert_871

theorem bound_872 : fixed.floor ⟨0,6,6,8⟩ (scores ⟨0,6,6,8⟩) :=
  Input.test_sound (q := (-350287)) (by decide +kernel) cert_872

theorem bound_873 : fixed.floor ⟨0,6,6,9⟩ (scores ⟨0,6,6,9⟩) :=
  Input.test_sound (q := (-3338)) (by decide +kernel) cert_873

theorem bound_874 : fixed.floor ⟨0,6,6,10⟩ (scores ⟨0,6,6,10⟩) :=
  Input.test_sound (q := (228439)) (by decide +kernel) cert_874

theorem bound_1026 : fixed.floor ⟨1,0,0,2⟩ (scores ⟨1,0,0,2⟩) :=
  Input.test_sound (q := (-1389191)) (by decide +kernel) cert_1026

theorem bound_1042 : fixed.floor ⟨1,0,1,2⟩ (scores ⟨1,0,1,2⟩) :=
  Input.test_sound (q := (-819120)) (by decide +kernel) cert_1042

theorem bound_1058 : fixed.floor ⟨1,0,2,2⟩ (scores ⟨1,0,2,2⟩) :=
  Input.test_sound (q := (-342377)) (by decide +kernel) cert_1058

theorem bound_1074 : fixed.floor ⟨1,0,3,2⟩ (scores ⟨1,0,3,2⟩) :=
  Input.test_sound (q := (10775)) (by decide +kernel) cert_1074

theorem bound_1090 : fixed.floor ⟨1,0,4,2⟩ (scores ⟨1,0,4,2⟩) :=
  Input.test_sound (q := (521949)) (by decide +kernel) cert_1090

theorem bound_1106 : fixed.floor ⟨1,0,5,2⟩ (scores ⟨1,0,5,2⟩) :=
  Input.test_sound (q := (467651)) (by decide +kernel) cert_1106

theorem bound_1122 : fixed.floor ⟨1,0,6,2⟩ (scores ⟨1,0,6,2⟩) :=
  Input.test_sound (q := (1739456)) (by decide +kernel) cert_1122

theorem bound_1170 : fixed.floor ⟨1,1,1,2⟩ (scores ⟨1,1,1,2⟩) :=
  Input.test_sound (q := (-265850)) (by decide +kernel) cert_1170

theorem bound_1186 : fixed.floor ⟨1,1,2,2⟩ (scores ⟨1,1,2,2⟩) :=
  Input.test_sound (q := (203322)) (by decide +kernel) cert_1186

theorem bound_1202 : fixed.floor ⟨1,1,3,2⟩ (scores ⟨1,1,3,2⟩) :=
  Input.test_sound (q := (552187)) (by decide +kernel) cert_1202

theorem bound_1218 : fixed.floor ⟨1,1,4,2⟩ (scores ⟨1,1,4,2⟩) :=
  Input.test_sound (q := (1054713)) (by decide +kernel) cert_1218

theorem bound_1234 : fixed.floor ⟨1,1,5,2⟩ (scores ⟨1,1,5,2⟩) :=
  Input.test_sound (q := (1001717)) (by decide +kernel) cert_1234

theorem bound_1250 : fixed.floor ⟨1,1,6,2⟩ (scores ⟨1,1,6,2⟩) :=
  Input.test_sound (q := (2276507)) (by decide +kernel) cert_1250

theorem bound_1314 : fixed.floor ⟨1,2,2,2⟩ (scores ⟨1,2,2,2⟩) :=
  Input.test_sound (q := (669414)) (by decide +kernel) cert_1314

theorem bound_1330 : fixed.floor ⟨1,2,3,2⟩ (scores ⟨1,2,3,2⟩) :=
  Input.test_sound (q := (1013209)) (by decide +kernel) cert_1330

theorem bound_1346 : fixed.floor ⟨1,2,4,2⟩ (scores ⟨1,2,4,2⟩) :=
  Input.test_sound (q := (1143848)) (by decide +kernel) cert_1346

theorem bound_1362 : fixed.floor ⟨1,2,5,2⟩ (scores ⟨1,2,5,2⟩) :=
  Input.test_sound (q := (1095786)) (by decide +kernel) cert_1362

theorem bound_1378 : fixed.floor ⟨1,2,6,2⟩ (scores ⟨1,2,6,2⟩) :=
  Input.test_sound (q := (2365659)) (by decide +kernel) cert_1378

theorem bound_1458 : fixed.floor ⟨1,3,3,2⟩ (scores ⟨1,3,3,2⟩) :=
  Input.test_sound (q := (1105397)) (by decide +kernel) cert_1458

theorem bound_1474 : fixed.floor ⟨1,3,4,2⟩ (scores ⟨1,3,4,2⟩) :=
  Input.test_sound (q := (1229728)) (by decide +kernel) cert_1474

theorem bound_1490 : fixed.floor ⟨1,3,5,2⟩ (scores ⟨1,3,5,2⟩) :=
  Input.test_sound (q := (1185193)) (by decide +kernel) cert_1490

theorem bound_1506 : fixed.floor ⟨1,3,6,2⟩ (scores ⟨1,3,6,2⟩) :=
  Input.test_sound (q := (2451326)) (by decide +kernel) cert_1506

theorem bound_1602 : fixed.floor ⟨1,4,4,2⟩ (scores ⟨1,4,4,2⟩) :=
  Input.test_sound (q := (1357603)) (by decide +kernel) cert_1602

theorem bound_1618 : fixed.floor ⟨1,4,5,2⟩ (scores ⟨1,4,5,2⟩) :=
  Input.test_sound (q := (1317626)) (by decide +kernel) cert_1618

theorem bound_1634 : fixed.floor ⟨1,4,6,2⟩ (scores ⟨1,4,6,2⟩) :=
  Input.test_sound (q := (2574922)) (by decide +kernel) cert_1634

theorem bound_1746 : fixed.floor ⟨1,5,5,2⟩ (scores ⟨1,5,5,2⟩) :=
  Input.test_sound (q := (1276865)) (by decide +kernel) cert_1746

theorem bound_1762 : fixed.floor ⟨1,5,6,2⟩ (scores ⟨1,5,6,2⟩) :=
  Input.test_sound (q := (2537092)) (by decide +kernel) cert_1762

theorem bound_1890 : fixed.floor ⟨1,6,6,2⟩ (scores ⟨1,6,6,2⟩) :=
  Input.test_sound (q := (3784102)) (by decide +kernel) cert_1890

end
end T22.Rank.Scalar
