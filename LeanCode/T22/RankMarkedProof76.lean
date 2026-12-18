import T22.RankMarkedBatch
import T22.RankMarkedRun76

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked76 {Y : Config} (s : Moment.Marked.Setup Y witness76.q witness76.word)
    (f : Forced Y witness76.q witness76.word) :
    ∀ i j k : Label, i < j → j < k →
      witness76.credit i j k ≤ tri (witness76.forms.roots Y) (witness76.forms.shares Y) i j k +
        Q bank76 witness76.word Y i j k +
        (if Strong.face witness76.q i j k then eval (triple witness76.word Y i j k)
          (extra76.poly witness76.q witness76.word i j k (split Y i j k)) else 0) :=
  batch_bound rows76 batch_blank76 batch_scan76 s f

#print axioms checked76
end T22.Labelled.Seal.Marked
