import T22.RankMarkedBatch
import T22.RankMarkedRun67

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked67 {Y : Config} (s : Moment.Marked.Setup Y witness67.q witness67.word)
    (f : Forced Y witness67.q witness67.word) :
    ∀ i j k : Label, i < j → j < k →
      witness67.credit i j k ≤ tri (witness67.forms.roots Y) (witness67.forms.shares Y) i j k +
        Q bank67 witness67.word Y i j k +
        (if Strong.face witness67.q i j k then eval (triple witness67.word Y i j k)
          (extra67.poly witness67.q witness67.word i j k (split Y i j k)) else 0) :=
  batch_bound rows67 batch_blank67 batch_scan67 s f

#print axioms checked67
end T22.Labelled.Seal.Marked
