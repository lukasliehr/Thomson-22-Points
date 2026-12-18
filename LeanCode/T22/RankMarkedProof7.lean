import T22.RankMarkedJoint
import T22.RankMarkedRun7

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked7 {Y : Config} (s : Moment.Marked.Setup Y witness7.q witness7.word)
    (f : Forced Y witness7.q witness7.word) :
    ∀ i j k : Label, i < j → j < k →
      witness7.credit i j k ≤ tri (witness7.forms.roots Y) (witness7.forms.shares Y) i j k +
        Q bank7 witness7.word Y i j k +
        (if Strong.face witness7.q i j k then eval (triple witness7.word Y i j k)
          (extra7.poly witness7.q witness7.word i j k (split Y i j k)) else 0) :=
  joint_bound rows7 joint_blank7 joint_scan7 s f

#print axioms checked7
end T22.Labelled.Seal.Marked
