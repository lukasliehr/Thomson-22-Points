import T22.RankMarkedBatch
import T22.RankMarkedRun109

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked109 {Y : Config} (s : Moment.Marked.Setup Y witness109.q witness109.word)
    (f : Forced Y witness109.q witness109.word) :
    ∀ i j k : Label, i < j → j < k →
      witness109.credit i j k ≤ tri (witness109.forms.roots Y) (witness109.forms.shares Y) i j k +
        Q bank109 witness109.word Y i j k +
        (if Strong.face witness109.q i j k then eval (triple witness109.word Y i j k)
          (extra109.poly witness109.q witness109.word i j k (split Y i j k)) else 0) :=
  batch_bound rows109 batch_blank109 batch_scan109 s f

#print axioms checked109
end T22.Labelled.Seal.Marked
