import T22.MomentColumns
import T22.MomentAdj
import T22.PriceDomain

/-! Exact moment conditions on the physical, marked completion.
We carry the full price-compatible data and orientation through
each relabelling, along with the statuses and product thresholds. -/
noncomputable section
namespace T22.Moment.Marked
open Endgame Census Strong DrawingCounts Rank.Labels
open scoped RealInnerProductSpace Classical

structure Context (Y : Config) (q : ℕ) : Prop where
  s : State Y q
  c : Price.Compatible Y q
  f : Price.Fan Y q
  weak : ¬Full Y q

variable {Y : Config} {q : ℕ} {σ : Equiv.Perm Vertex} {i j k l : Vertex}

theorem face_shift (h : Iso q q σ) (e : face q i j k = true) :
    face q (σ i) (σ j) (σ k) = true :=
  by simpa only [face,h i j,h i k,h j k] using e

theorem compatible (h : Price.Compatible Y q) (hg : Iso q q σ) :
    Price.Compatible (Y ∘ σ) q :=
  have eq : (∑ i, (Rank.degree q i - degree (Y ∘ σ) i)) =
      ∑ i, (Rank.degree q i - degree Y i) :=
    (Finset.sum_congr rfl fun i _ => congrArg₂ Nat.sub (hg.deg i)
      (Price.relabel_degree Y σ i)).trans (Equiv.sum_comp σ (fun i => Rank.degree q i - degree Y i))
  have ne : nDeg (Y ∘ σ) 4 + nDeg (Y ∘ σ) 7 = nDeg Y 4 + nDeg Y 7 :=
    congrArg₂ Nat.add (Price.relabel_counts _ _ _) (Price.relabel_counts _ _ _)
  have ds (i) : Rank.degree q i - degree (Y ∘ σ) i = Rank.degree q (σ i) - degree Y (σ i) :=
    congrArg₂ Nat.sub (hg.deg i) (Price.relabel_degree Y σ i)
  ⟨Interval.transported_gaps h.gaps _,fun i => (Price.relabel_degree _ _ i).trans_le (h.upper _),
   eq.trans_le h.ends,ne.trans_le h.defect,fun e => ne.trans_le (h.near (eq.symm.trans_le e)),
   fun i => (ds i).trans_le ((h.localBound _).trans_eq (Price.relabel_degree _ _ _).symm),
   fun i hi => (ds i).trans_le (h.six _ ((Price.relabel_degree _ _ _).symm.trans hi)),
   fun i hi => (ds i).trans_le (h.seven _ ((Price.relabel_degree _ _ _).symm.trans hi))⟩

theorem fan (h : Price.Fan Y q) (hg : Iso q q σ) :
    Price.Fan (Y ∘ σ) q where
  proper a := h.proper (face_shift hg a)
  opposite a b ne := h.opposite (face_shift hg a) (face_shift hg b) (σ.injective.ne ne)
  sector a b := h.sector (face_shift hg a) ((hg _ _).symm.trans b)

theorem Context.relabel (h : Context Y q) (hg : Iso q q σ) : Context (Y ∘ σ) q :=
  ⟨relabel_state h.s hg,compatible h.c hg,fan h.f hg,relabel_nonempty h.weak hg⟩

end T22.Moment.Marked
