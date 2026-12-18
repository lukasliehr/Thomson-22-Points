import T22.RankSecond00
import T22.RankSecond01
import T22.RankSecond02
import T22.RankSecond03
import T22.RankSecond04
import T22.RankSecond05
import T22.RankSecond06
import T22.RankSecond07
import T22.RankSecond08
import T22.RankSecond09
import T22.RankSecond10
import T22.RankSecond11
import T22.RankSecond12
import T22.RankSecond13
import T22.RankSecond14
import T22.RankSecond15
import T22.RankSecond16
import T22.RankSecond17
import T22.RankSecond18
import T22.RankSecond19
import T22.RankSecond20
import T22.RankSecond21
import T22.RankSecond22
import T22.RankSecond23
import T22.RankSecond24
import T22.RankSpan

namespace T22.Rank.Direct.Second
open Scalar Curve
def validRow (v : Kind) : Prop :=
  ∀ m, allowed m v → test m v (select m v.key)

theorem bidRows :
    span (fun i => span (fun j =>
      span (fun c => validRow ⟨0,i,j,c⟩) 0 (i+5) ∧ validRow ⟨1,i,j,2⟩)
      i (7-i)) 0 7 :=
  ⟨⟨⟨⟨g0,g1,g2,g3,g4,trivial⟩,g1026⟩,
     ⟨⟨g16,g17,g18,g19,g20,trivial⟩,g1042⟩,
     ⟨⟨g32,g33,g34,g35,g36,trivial⟩,g1058⟩,
     ⟨⟨g48,g49,g50,g51,g52,trivial⟩,g1074⟩,
     ⟨⟨g64,g65,g66,g67,g68,trivial⟩,g1090⟩,
     ⟨⟨g80,g81,g82,g83,g84,trivial⟩,g1106⟩,
     ⟨⟨g96,g97,g98,g99,g100,trivial⟩,g1122⟩,trivial⟩,
   ⟨⟨⟨g144,g145,g146,g147,g148,g149,trivial⟩,g1170⟩,
     ⟨⟨g160,g161,g162,g163,g164,g165,trivial⟩,g1186⟩,
     ⟨⟨g176,g177,g178,g179,g180,g181,trivial⟩,g1202⟩,
     ⟨⟨g192,g193,g194,g195,g196,g197,trivial⟩,g1218⟩,
     ⟨⟨g208,g209,g210,g211,g212,g213,trivial⟩,g1234⟩,
     ⟨⟨g224,g225,g226,g227,g228,g229,trivial⟩,g1250⟩,trivial⟩,
   ⟨⟨⟨g288,g289,g290,g291,g292,g293,g294,trivial⟩,g1314⟩,
     ⟨⟨g304,g305,g306,g307,g308,g309,g310,trivial⟩,g1330⟩,
     ⟨⟨g320,g321,g322,g323,g324,g325,g326,trivial⟩,g1346⟩,
     ⟨⟨g336,g337,g338,g339,g340,g341,g342,trivial⟩,g1362⟩,
     ⟨⟨g352,g353,g354,g355,g356,g357,g358,trivial⟩,g1378⟩,trivial⟩,
   ⟨⟨⟨g432,g433,g434,g435,g436,g437,g438,g439,trivial⟩,g1458⟩,
     ⟨⟨g448,g449,g450,g451,g452,g453,g454,g455,trivial⟩,g1474⟩,
     ⟨⟨g464,g465,g466,g467,g468,g469,g470,g471,trivial⟩,g1490⟩,
     ⟨⟨g480,g481,g482,g483,g484,g485,g486,g487,trivial⟩,g1506⟩,trivial⟩,
   ⟨⟨⟨g576,g577,g578,g579,g580,g581,g582,g583,g584,trivial⟩,g1602⟩,
     ⟨⟨g592,g593,g594,g595,g596,g597,g598,g599,g600,trivial⟩,g1618⟩,
     ⟨⟨g608,g609,g610,g611,g612,g613,g614,g615,g616,trivial⟩,g1634⟩,trivial⟩,
   ⟨⟨⟨g720,g721,g722,g723,g724,g725,g726,g727,g728,g729,trivial⟩,g1746⟩,
     ⟨⟨g736,g737,g738,g739,g740,g741,g742,g743,g744,g745,trivial⟩,g1762⟩,trivial⟩,
   ⟨⟨⟨g864,g865,g866,g867,g868,g869,g870,g871,g872,g873,g874,trivial⟩,g1890⟩,trivial⟩,trivial⟩

theorem guarantee_bound {v : Kind} (hv : v.valid) : validRow v :=
  match v, hv with
  | ⟨e,i,j,c⟩, ⟨hij,hj,hcase⟩ =>
    have hj' : j ≤ 6 := hj
    have hi : i ≤ 6 := hij.trans hj
    have h := ((span.get (i := i) bidRows (by omega) (by omega)))
    have h' := span.get (i := j) h hij (by omega)
    hcase.elim
      (fun hh => by
        obtain ⟨rfl,hc⟩ := hh
        have hc' : c ≤ i+4 := hc
        exact span.get (i := c) h'.1 (by omega) (by omega))
      (fun hh => by
        obtain ⟨rfl,rfl⟩ := hh
        exact h'.2)



theorem envelope (m : Mode) (v : Kind) (hv : v.valid) (hm : allowed m v) :
    test m v (select m v.key) :=
  guarantee_bound hv m hm

#print axioms envelope
end T22.Rank.Direct.Second
