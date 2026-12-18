import T22.RankMarkedJoint
import T22.RankMarkedRun14

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked14 {Y : Config} (s : Moment.Marked.Setup Y witness14.q witness14.word)
    (f : Forced Y witness14.q witness14.word) :
    ∀ i j k : Label, i < j → j < k →
      witness14.credit i j k ≤ tri (witness14.forms.roots Y) (witness14.forms.shares Y) i j k +
        Q bank14 witness14.word Y i j k +
        (if Strong.face witness14.q i j k then eval (triple witness14.word Y i j k)
          (extra14.poly witness14.q witness14.word i j k (split Y i j k)) else 0) :=
  joint_bound rows14 joint_blank14 joint_scan14 s f

#print axioms checked14
end T22.Labelled.Seal.Marked
