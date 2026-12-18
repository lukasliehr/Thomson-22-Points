import T22.PregraphWeakResult
import T22.PregraphInsertReady
import T22.PregraphCertified

/-! The energy margin rules out six inserted diagonals. Carry the
result on the actual marked labels under a certified reordering. -/
noncomputable section
namespace T22.Pregraph
open Drawing

theorem insertBudget : rowInsert.canCap levyInsert := by decide +kernel

variable {Y : Config} {T : Atlas} {q g : ℕ} {σ : Equiv.Perm (Fin 22)}

theorem within (h : rowInsert.Checked) (u : rowInsert.Levy levyInsert)
    (s : Census.State Y q) (he : Eligible T q) (hc : Certified Y T q)
    (hb : Budget Y T) (sg : Signed Y T) :
    (∑ i, (Price.actual Y q i).card) ≤ 10 :=
  have self : Census.Iso q q (Equiv.refl _) := fun _ _ => rfl
  Data.count_cap rowInsert ⟨Y,q,T,he,hc,s,Price.fan he sg self,degree7 s he hc hb sg⟩
    preparedInsert h u insertBudget rfl (mesh_extremes s he hc hb sg)

theorem within_iso (h : rowInsert.Checked) (u : rowInsert.Levy levyInsert)
    (s : Census.State Y q) (he : Eligible T q) (hc : Certified Y T q)
    (hb : Budget Y T) (sg : Signed Y T) (e : Census.Iso q g σ) :
    (∑ i, (Price.actual (Y ∘ σ) g i).card) ≤ 10 :=
  have t : Census.State (Y ∘ σ) g := Census.prepare s.minimal s.bound he hc e
  have k (i : Fin 22) : (Price.actual (Y ∘ σ) g i).card = (Price.actual Y q (σ i)).card :=
    (Price.actual_size t i).trans <|
      (congrArg₂ Nat.sub (e.deg i) (Price.relabel_degree Y σ i)).trans (Price.actual_size s (σ i)).symm
  ((Finset.sum_congr rfl (fun i _ => k i)).trans (Equiv.sum_comp σ
    (fun i => (Price.actual Y q i).card))).trans_le (within h u s he hc hb sg)

end T22.Pregraph
#print axioms T22.Pregraph.within_iso
