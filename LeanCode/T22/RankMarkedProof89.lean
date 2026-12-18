import T22.RankMarkedJoint
import T22.RankMarkedRun89

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked89 {Y : Config} (s : Moment.Marked.Setup Y witness89.q witness89.word)
    (f : Forced Y witness89.q witness89.word) :
    ∀ i j k : Label, i < j → j < k →
      witness89.credit i j k ≤ tri (witness89.forms.roots Y) (witness89.forms.shares Y) i j k +
        Q bank89 witness89.word Y i j k +
        (if Strong.face witness89.q i j k then eval (triple witness89.word Y i j k)
          (extra89.poly witness89.q witness89.word i j k (split Y i j k)) else 0) :=
  joint_bound rows89 joint_blank89 joint_scan89 s f

#print axioms checked89
end T22.Labelled.Seal.Marked
