import T22.RankMarkedJoint
import T22.RankMarkedRun5

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked5 {Y : Config} (s : Moment.Marked.Setup Y witness5.q witness5.word)
    (f : Forced Y witness5.q witness5.word) :
    ∀ i j k : Label, i < j → j < k →
      witness5.credit i j k ≤ tri (witness5.forms.roots Y) (witness5.forms.shares Y) i j k +
        Q bank5 witness5.word Y i j k +
        (if Strong.face witness5.q i j k then eval (triple witness5.word Y i j k)
          (extra5.poly witness5.q witness5.word i j k (split Y i j k)) else 0) :=
  joint_bound rows5 joint_blank5 joint_scan5 s f

#print axioms checked5
end T22.Labelled.Seal.Marked
