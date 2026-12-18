import T22.RankMarkedBatch
import T22.RankMarkedRun9

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked9 {Y : Config} (s : Moment.Marked.Setup Y witness9.q witness9.word)
    (f : Forced Y witness9.q witness9.word) :
    ∀ i j k : Label, i < j → j < k →
      witness9.credit i j k ≤ tri (witness9.forms.roots Y) (witness9.forms.shares Y) i j k +
        Q bank9 witness9.word Y i j k +
        (if Strong.face witness9.q i j k then eval (triple witness9.word Y i j k)
          (extra9.poly witness9.q witness9.word i j k (split Y i j k)) else 0) :=
  batch_bound rows9 batch_blank9 batch_scan9 s f

#print axioms checked9
end T22.Labelled.Seal.Marked
