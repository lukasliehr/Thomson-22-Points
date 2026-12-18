import T22.RankBounds

/-! Exhaustive use of all 196 nonedge and 28 edge rows. -/
noncomputable section
namespace T22.Rank.Scalar
open Thomson22.Scalar

def span (P : ℕ → Prop) : ℕ → ℕ → Prop
  | _, 0 => True
  | a, n+1 => P a ∧ span P (a+1) n

theorem span.get {P : ℕ → Prop} : ∀ {n a i : ℕ},
    span P a n → a ≤ i → i < a+n → P i
  | 0, _, _, _, ha, hb => by omega
  | n+1, a, i, h, ha, hb =>
    if e : i = a then e.symm ▸ h.1 else
      span.get (n := n) h.2 (by omega) (by omega)

def protectedRow (v : Kind) : Prop := fixed.floor v (scores v)

theorem rows :
    span (fun i => span (fun j =>
      span (fun c => protectedRow ⟨0,i,j,c⟩) 0 (i+5) ∧ protectedRow ⟨1,i,j,2⟩)
      i (7-i)) 0 7 :=
  ⟨⟨⟨⟨bound_0,bound_1,bound_2,bound_3,bound_4,trivial⟩,bound_1026⟩,
     ⟨⟨bound_16,bound_17,bound_18,bound_19,bound_20,trivial⟩,bound_1042⟩,
     ⟨⟨bound_32,bound_33,bound_34,bound_35,bound_36,trivial⟩,bound_1058⟩,
     ⟨⟨bound_48,bound_49,bound_50,bound_51,bound_52,trivial⟩,bound_1074⟩,
     ⟨⟨bound_64,bound_65,bound_66,bound_67,bound_68,trivial⟩,bound_1090⟩,
     ⟨⟨bound_80,bound_81,bound_82,bound_83,bound_84,trivial⟩,bound_1106⟩,
     ⟨⟨bound_96,bound_97,bound_98,bound_99,bound_100,trivial⟩,bound_1122⟩,trivial⟩,
   ⟨⟨⟨bound_144,bound_145,bound_146,bound_147,bound_148,bound_149,trivial⟩,bound_1170⟩,
     ⟨⟨bound_160,bound_161,bound_162,bound_163,bound_164,bound_165,trivial⟩,bound_1186⟩,
     ⟨⟨bound_176,bound_177,bound_178,bound_179,bound_180,bound_181,trivial⟩,bound_1202⟩,
     ⟨⟨bound_192,bound_193,bound_194,bound_195,bound_196,bound_197,trivial⟩,bound_1218⟩,
     ⟨⟨bound_208,bound_209,bound_210,bound_211,bound_212,bound_213,trivial⟩,bound_1234⟩,
     ⟨⟨bound_224,bound_225,bound_226,bound_227,bound_228,bound_229,trivial⟩,bound_1250⟩,trivial⟩,
   ⟨⟨⟨bound_288,bound_289,bound_290,bound_291,bound_292,bound_293,bound_294,trivial⟩,bound_1314⟩,
     ⟨⟨bound_304,bound_305,bound_306,bound_307,bound_308,bound_309,bound_310,trivial⟩,bound_1330⟩,
     ⟨⟨bound_320,bound_321,bound_322,bound_323,bound_324,bound_325,bound_326,trivial⟩,bound_1346⟩,
     ⟨⟨bound_336,bound_337,bound_338,bound_339,bound_340,bound_341,bound_342,trivial⟩,bound_1362⟩,
     ⟨⟨bound_352,bound_353,bound_354,bound_355,bound_356,bound_357,bound_358,trivial⟩,bound_1378⟩,trivial⟩,
   ⟨⟨⟨bound_432,bound_433,bound_434,bound_435,bound_436,bound_437,bound_438,bound_439,trivial⟩,bound_1458⟩,
     ⟨⟨bound_448,bound_449,bound_450,bound_451,bound_452,bound_453,bound_454,bound_455,trivial⟩,bound_1474⟩,
     ⟨⟨bound_464,bound_465,bound_466,bound_467,bound_468,bound_469,bound_470,bound_471,trivial⟩,bound_1490⟩,
     ⟨⟨bound_480,bound_481,bound_482,bound_483,bound_484,bound_485,bound_486,bound_487,trivial⟩,bound_1506⟩,trivial⟩,
   ⟨⟨⟨bound_576,bound_577,bound_578,bound_579,bound_580,bound_581,bound_582,bound_583,bound_584,trivial⟩,bound_1602⟩,
     ⟨⟨bound_592,bound_593,bound_594,bound_595,bound_596,bound_597,bound_598,bound_599,bound_600,trivial⟩,bound_1618⟩,
     ⟨⟨bound_608,bound_609,bound_610,bound_611,bound_612,bound_613,bound_614,bound_615,bound_616,trivial⟩,bound_1634⟩,trivial⟩,
   ⟨⟨⟨bound_720,bound_721,bound_722,bound_723,bound_724,bound_725,bound_726,bound_727,bound_728,bound_729,trivial⟩,bound_1746⟩,
     ⟨⟨bound_736,bound_737,bound_738,bound_739,bound_740,bound_741,bound_742,bound_743,bound_744,bound_745,trivial⟩,bound_1762⟩,trivial⟩,
   ⟨⟨⟨bound_864,bound_865,bound_866,bound_867,bound_868,bound_869,bound_870,bound_871,bound_872,bound_873,bound_874,trivial⟩,bound_1890⟩,trivial⟩,trivial⟩

theorem floor_bound {v : Kind} (hv : v.valid) : fixed.floor v (scores v) :=
  match v, hv with
  | ⟨e,i,j,c⟩, ⟨hij,hj,hcase⟩ =>
    have hj' : j ≤ 6 := hj
    have hi : i ≤ 6 := hij.trans hj
    have h := ((span.get (i := i) rows (by omega) (by omega)))
    have h' := span.get (i := j) h hij (by omega)
    hcase.elim
      (fun hh => by
        obtain ⟨rfl,hc⟩ := hh
        have hc' : c ≤ i+4 := hc
        exact span.get (i := c) h'.1 (by omega) (by omega))
      (fun hh => by
        obtain ⟨rfl,rfl⟩ := hh
        exact h'.2)

end T22.Rank.Scalar
