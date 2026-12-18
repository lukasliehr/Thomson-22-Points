import T22.State

/-! Relabel the numerical and combinatorial information needed by the price test. -/
noncomputable section
namespace T22.Price
open Finset DrawingCounts
open scoped RealInnerProductSpace

structure Compatible (Y : Config) (g : ℕ) : Prop where
  gaps : Drawing.Gaps Y
  upper (i : Fin 22) : degree Y i ≤ 7
  ends : (∑ i, (Rank.degree g i - degree Y i)) ≤ 12
  defect : nDeg Y 4 + nDeg Y 7 ≤ 5
  near : (∑ i, (Rank.degree g i - degree Y i)) ≤ 2 → nDeg Y 4 + nDeg Y 7 ≤ 4
  localBound (i : Fin 22) : Rank.degree g i - degree Y i ≤ degree Y i
  six (i : Fin 22) : degree Y i = 6 → Rank.degree g i - degree Y i ≤ 3
  seven (i : Fin 22) : degree Y i = 7 → Rank.degree g i - degree Y i ≤ 1

variable {Y : Config} {q g : ℕ} {T : Drawing.Atlas} {σ : Equiv.Perm (Fin 22)}

theorem permCard (σ : Equiv.Perm (Fin 22)) (x y : Finset (Fin 22))
    (h : ∀ i, i ∈ x ↔ σ i ∈ y) : x.card = y.card :=
  card_bij (fun i _ => σ i) (fun i hi => (h i).mp hi)
    (fun _ _ _ _ he => σ.injective he)
    (fun i hi => ⟨σ.symm i,(h _).mpr ((σ.apply_symm_apply i).symm ▸ hi),σ.apply_symm_apply i⟩)

theorem relabel_neighbors (Y : Config) (σ : Equiv.Perm (Fin 22)) (i j : Fin 22) :
    j ∈ neighbors (Y ∘ σ) i ↔ σ j ∈ neighbors Y (σ i) := by
  simp only [mem_neighbors, Function.comp_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem relabel_degree (Y : Config) (σ : Equiv.Perm (Fin 22)) (i : Fin 22) :
    degree (Y ∘ σ) i = degree Y (σ i) := permCard σ _ _ (relabel_neighbors Y σ i)

theorem relabel_common (Y : Config) (σ : Equiv.Perm (Fin 22)) (i j : Fin 22) :
    common (Y ∘ σ) i j = common Y (σ i) (σ j) :=
  permCard σ _ _ fun k => by simp only [mem_inter, relabel_neighbors]

theorem relabel_counts (Y : Config) (σ : Equiv.Perm (Fin 22)) (k : ℕ) :
    nDeg (Y ∘ σ) k = nDeg Y k :=
  permCard σ _ _ fun i => by simp only [mem_filter,mem_univ,relabel_degree]

theorem compatible (he : Drawing.Eligible T q) (hc : Drawing.Certified Y T q)
    (hb : Drawing.Budget Y T) (h : Census.Iso q g σ) : Compatible (Y ∘ σ) g :=
  have e (i : Fin 22) : Rank.degree g i = T.degree (σ i) := (h.deg i).trans (he.encode.degree _)
  have hh : (∑ i, (Rank.degree g i - degree (Y ∘ σ) i)) = ∑ i, (T.degree i - degree Y i) :=
    (sum_congr rfl fun i _ => congrArg₂ Nat.sub (e i) (relabel_degree Y σ i)).trans
      (Equiv.sum_comp σ (fun i => T.degree i - degree Y i))
  have hd : nDeg (Y ∘ σ) 4 + nDeg (Y ∘ σ) 7 = nDeg Y 4 + nDeg Y 7 :=
    congrArg₂ Nat.add (relabel_counts _ _ _) (relabel_counts _ _ _)
  ⟨⟨fun _ _ ne => hc.gaps.cap _ _ (σ.injective.ne ne),
     fun i j ne ht => (hc.gaps.one _ _ (σ.injective.ne ne) ht).trans_eq (relabel_common Y σ i j).symm,
     fun i j ne ht => (hc.gaps.two _ _ (σ.injective.ne ne) ht).trans_eq (relabel_common Y σ i j).symm⟩,
   fun i => (relabel_degree Y σ i).trans_le (hb.upper _), hh.trans_le hb.ends,
   hd.trans_le hb.defect, fun hm => hd.trans_le (hb.near (hh.symm.trans_le hm)),
   fun i => by simpa only [e,relabel_degree] using hb.localBound (σ i),
   fun i hi => by simpa only [e,relabel_degree] using hb.six (σ i) ((relabel_degree Y σ i).symm.trans hi),
   fun i hi => by simpa only [e,relabel_degree] using hb.seven (σ i) ((relabel_degree Y σ i).symm.trans hi)⟩

end T22.Price
