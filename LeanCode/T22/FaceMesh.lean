import T22.FaceBudget
import T22.RankPath

/-! C06 common-neighbor data imply all the gap hypotheses in Rank.Mesh. -/
noncomputable section
open Finset T22.DrawingCounts
open scoped Classical RealInnerProductSpace
namespace T22.Drawing

structure Gaps (Y : Config) : Prop where
  cap (i j : Label) : i ≠ j → ⟪Y i, Y j⟫ < 0.795
  one (i j : Label) : i ≠ j → ⟪Y i, Y j⟫ ∈ Set.Icc (0.115 : ℝ) 0.626 →
    1 ≤ common Y i j
  two (i j : Label) : i ≠ j → ⟪Y i, Y j⟫ ∈ Set.Icc (0.435 : ℝ) 0.515 →
    2 ≤ common Y i j

variable {Y : Config} {T : Atlas} {i j : Label}

theorem Gaps.single_rim (g : Gaps Y) (e : Adj Y i j) (hc : common Y i j ≤ 1) :
    0.515 < ⟪Y i, Y j⟫ :=
  have h := mem_neighbors.mp e
  lt_of_not_ge fun hu => (by decide : ¬ 2 ≤ 1)
    ((g.two i j h.1.symm ⟨(by norm_num : (0.435:ℝ) ≤ 0.475).trans h.2, hu⟩).trans hc)

theorem Gaps.double_rim (g : Gaps Y) (e : Adj Y i j) (hc : common Y i j = 0) :
    0.626 < ⟪Y i, Y j⟫ :=
  have h := mem_neighbors.mp e
  lt_of_not_ge fun hu => (by decide : ¬ 1 ≤ 0)
    ((g.one i j h.1.symm ⟨(by norm_num : (0.115:ℝ) ≤ 0.475).trans h.2, hu⟩).trans hc.le)

def Encodes (T : Atlas) (q : ℕ) := ∀ i j, Rank.Labels.edge q i j = true ↔ T.edge i j

variable {q : ℕ}

theorem Encodes.neighbors (enc : Encodes T q) (i : Label) :
    Rank.neighbors q i = T.nbr i :=
  Finset.ext fun j => by simp only [Rank.neighbors,mem_filter,mem_univ,true_and,Atlas.mem_nbr,enc i j]

theorem Encodes.common (enc : Encodes T q) (i j : Label) :
    Rank.common q i j = (T.nbr i ∩ T.nbr j).card := by
  rw [← Rank.common_card,enc.neighbors,enc.neighbors]

theorem Encodes.degree (enc : Encodes T q) (i : Label) :
    Rank.degree q i = T.degree i :=
  calc
    _ = ∑ j, (Rank.Labels.edge q i j).toNat := Rank.degree_eq q i
    _ = ∑ j : Label, if T.edge i j then 1 else 0 := sum_congr rfl fun j _ =>
      by simp only [← enc i j]; cases Rank.Labels.edge q i j <;> simp
    _ = T.degree i := by simp [Atlas.degree,Atlas.nbr]

variable {E F : Type} [Fintype E] {M : Map E F} {d : ℕ} {h : Contacts Y M}

theorem Completed.common_le (r : Completed h T d) (enc : Encodes T q) (i j : Label) :
    common Y i j ≤ Rank.common q i j :=
  have sub (a : Label) : neighbors Y a ⊆ T.nbr a :=
    fun _ e => Atlas.mem_nbr.mpr (r.path.mono e)
  (card_le_card (inter_subset_inter (sub i) (sub j))).trans (enc.common i j).ge

theorem Completed.mesh (r : Completed h T d) (ha : h.atlas.Regular) (hd : Degrees Y)
    (sec : Sectors h.atlas) (g : Gaps Y) (enc : Encodes T q)
    (metric : ∀ i j, T.edge i j → 0.334978 ≤ ⟪Y i, Y j⟫) :
    Rank.Mesh Y q :=
  have hh (i j : Label) (ij : i < j) (he : Rank.Labels.edge q i j = false) :
      ⟪Y i,Y j⟫ < 0.475 :=
    lt_of_not_ge fun hp =>
      have ht : Adj Y i j := mem_neighbors.mpr ⟨ij.ne.symm,hp⟩
      Bool.false_ne_true (he.symm.trans ((enc i j).mpr (r.path.mono ht)))
  have hdeg (i) : 4 ≤ Rank.degree q i ∧ Rank.degree q i ≤ 10 :=
    (enc.degree i).symm ▸ r.degree_range ha hd sec i
  have adj (i j : Label) (_ : i < j) (e : Rank.Labels.edge q i j = true) :
      Rank.common q i j = 2 := (enc.common i j).trans
       (Atlas.common_two r.sphere.toRegular r.triangles ((enc i j).mp e))
  ⟨⟨hdeg,adj⟩, fun i j ne => (g.cap i j ne).le,
   fun i j e => metric i j ((enc i j).mp e),
   fun i j _ e hem =>
     have ij := (enc i j).mp e
     have hi := hdeg i
     have hj := hdeg j
     (show Rank.degree q i = 4 ∨ Rank.degree q j = 4 by omega).elim
       (fun ei => r.full hd ij ((enc.degree i).symm.trans ei))
       (fun ej => (r.full hd (r.sphere.rev ij) ((enc.degree j).symm.trans ej)).trans_eq
          (real_inner_comm _ _)),
   fun i j ij he => (hh i j ij he).le,
   fun i j ij he hc => le_of_not_gt fun ht =>
     have hn := g.one i j ij.ne ⟨ht.le,(hh i j ij he).le.trans (by norm_num)⟩
     (by decide : ¬ 1 ≤ 0) (hn.trans ((r.common_le enc i j).trans hc.le)),
   fun i j ij he hc => le_of_not_gt fun ht =>
     have hn := g.two i j ij.ne ⟨ht.le,(hh i j ij he).le.trans (by norm_num)⟩
     (by decide : ¬ 2 ≤ 1) (hn.trans ((r.common_le enc i j).trans hc.le))⟩

end T22.Drawing
