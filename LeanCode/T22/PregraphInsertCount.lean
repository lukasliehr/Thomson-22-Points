import T22.PregraphInsertBound
import T22.PregraphInsertFull

/-! The total number of contacts is the number of completed mesh
edges minus the inserted diagonals. Both counts use the original
configuration. -/
noncomputable section
namespace T22.Pregraph
open Drawing Finset

variable {Y : Config} {T : Atlas} {q g : ℕ} {σ : Equiv.Perm (Fin 22)}

theorem counted (s : Census.State Y q) (he : Eligible T q)
    (few : (∑ i, (Price.actual Y q i).card) ≤ 10)
    (stats : DrawingCounts.DrawingStats Y) : 55 ≤ stats.edges :=
  have step (i : Fin 22) :
      DrawingCounts.degree Y i + (Price.actual Y q i).card = T.degree i :=
    have lower : DrawingCounts.degree Y i ≤ Rank.degree q i :=
      (card_le_card (Price.subset s i)).trans_eq (Price.degree_card q i)
    (congrArg (DrawingCounts.degree Y i + ·) (Price.actual_size s i)).trans
      ((Nat.add_sub_of_le lower).trans (he.encode.degree i))
  have count : DrawingCounts.sumDeg Y + ∑ i, (Price.actual Y q i).card = 120 :=
    (sum_add_distrib (s:=univ) (f:=DrawingCounts.degree Y)
      (g:=fun i => (Price.actual Y q i).card)).symm.trans
        ((sum_congr rfl (fun i _ => step i)).trans he.darts)
  by rw [stats.twice] at count; omega


theorem many_contacts
    (s : Census.State Y q) (he : Eligible T q) (hc : Certified Y T q)
    (hb : Budget Y T) (sg : Signed Y T) (stats : DrawingCounts.DrawingStats Y) :
    55 ≤ stats.edges :=
  counted s he (within Insert.full Insert.levy s he hc hb sg) stats

theorem at_most_five
    (s : Census.State Y q) (he : Eligible T q) (hc : Certified Y T q)
    (hb : Budget Y T) (sg : Signed Y T) (e : Census.Iso q g σ) :
    (∑ i, (Price.actual (Y ∘ σ) g i).card) ≤ 10 :=
  within_iso Insert.full Insert.levy s he hc hb sg e

end T22.Pregraph
#print axioms T22.Pregraph.many_contacts
#print axioms T22.Pregraph.at_most_five
