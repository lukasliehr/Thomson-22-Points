import T22.RankMarkedJoint
import T22.RankMarkedRun6

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked6 {Y : Config} (s : Moment.Marked.Setup Y witness6.q witness6.word)
    (f : Forced Y witness6.q witness6.word) :
    ∀ i j k : Label, i < j → j < k →
      witness6.credit i j k ≤ tri (witness6.forms.roots Y) (witness6.forms.shares Y) i j k +
        Q bank6 witness6.word Y i j k +
        (if Strong.face witness6.q i j k then eval (triple witness6.word Y i j k)
          (extra6.poly witness6.q witness6.word i j k (split Y i j k)) else 0) :=
  joint_bound rows6 joint_blank6 joint_scan6 s f

#print axioms checked6
end T22.Labelled.Seal.Marked
