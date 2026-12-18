import T22.RankMarkedBatch
import T22.RankMarkedRun58

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked58 {Y : Config} (s : Moment.Marked.Setup Y witness58.q witness58.word)
    (f : Forced Y witness58.q witness58.word) :
    ∀ i j k : Label, i < j → j < k →
      witness58.credit i j k ≤ tri (witness58.forms.roots Y) (witness58.forms.shares Y) i j k +
        Q bank58 witness58.word Y i j k +
        (if Strong.face witness58.q i j k then eval (triple witness58.word Y i j k)
          (extra58.poly witness58.q witness58.word i j k (split Y i j k)) else 0) :=
  batch_bound rows58 batch_blank58 batch_scan58 s f

#print axioms checked58
end T22.Labelled.Seal.Marked
