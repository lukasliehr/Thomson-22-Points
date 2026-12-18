import T22.RefSegments
import T22.RefData
import T22.RefTotal
import T22.LocalLabelled

/-! C05. The remaining algebraic inputs concern the polynomial identities
and the directed rounding of the local terms. All product intervals,
all chord inequalities, and the numerical summation are checked here. -/
noncomputable section
namespace T22.Labelled
open CAP.ThreePoint

structure Forms where
  data : Data
  pair : Label → Label → Witness
  triple : Label → Label → Label → Witness

def sheet (f : Forms) : Sheet where
  data := f.data
  I i j := (Reference.segment i j).prod
  chord i j := (Reference.segment i j).dist
  pair := f.pair
  triple := f.triple

structure LocalChecks (f : Forms) : Prop where
  pair : ∀ i j, i ≠ j → (sheet f).PairCheck (penaltyExtra Reference.center) i j
  triple : ∀ i j k, Distinct3 i j k → (sheet f).TripleCheck i j k
  rounded : refLedger.Rounding (sheet f)

def Realized : Prop := ∃ f, LocalChecks f

theorem certified_of_realized (h : Realized) : Certified :=
  let ⟨f,hf⟩ := h
  have total : 185.287535345521810745 ≤ (sheet f).bound :=
    (show (185.287535345521810745 : ℝ) =
      (↑(185287535345521810745 : ℕ) : ℝ) / 10^18 by norm_num).trans_le
      (Ledger.total_sound refVerified hf.rounded)
  ⟨sheet f, ⟨hf.pair,hf.triple,total⟩, fun _ ha hd => Reference.in_box ha hd⟩

end T22.Labelled

namespace T22.Reference

theorem comparison {s : ℝ} {Y : Config} (h : Labelled.Realized)
    (hs : s ∈ Set.Icc s₀ (s₀ + 1 / 10^104)) (ha : admissible Y) (hy : Domain Y) :
    Local.Comparison (P s) Y :=
  Labelled.comparison_of_certified (Labelled.certified_of_realized h) hs ha hy

end T22.Reference
