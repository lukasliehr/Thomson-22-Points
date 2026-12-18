import T22.PriceCompatible
import T22.PriceCancel

/-! For each vertex, the actual insertions are exactly the neighbors
of the triangulation that are absent from the contact graph. -/
noncomputable section
namespace T22.Price
open Finset Rank Rank.Labels Rank.Star
open scoped RealInnerProductSpace

def actual (Y : Config) (q : ℕ) : Marking :=
  fun i => Rank.neighbors q i \ DrawingCounts.neighbors Y i

variable {q : ℕ} {Y : Config} {i j : Label}

theorem neighbor (q : ℕ) (i j : Label) : j ∈ Rank.neighbors q i ↔ edge q i j = true :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem different (h : edge q i j = true) : i ≠ j :=
  fun e => Bool.false_ne_true ((edge_diag q j).symm.trans (e ▸ h))

theorem inserted : j ∈ actual Y q i ↔ edge q i j = true ∧ ⟪Y i,Y j⟫ < 0.475 :=
  mem_sdiff.trans ⟨fun ⟨hm,hn⟩ =>
    have e := (neighbor _ _ _).mp hm
    ⟨e,lt_of_not_ge (fun a => hn (DrawingCounts.mem_neighbors.mpr ⟨(different e).symm,a⟩))⟩,
    fun ⟨e,h⟩ => ⟨(neighbor _ _ _).mpr e,
      fun hn => h.not_ge (DrawingCounts.mem_neighbors.mp hn).2⟩⟩

theorem reverse : j ∈ actual Y q i ↔ i ∈ actual Y q j :=
  inserted.trans ((and_congr (congrArg (· = true) (edge_swap q i j)).to_iff
    (congrArg (· < 0.475) (real_inner_comm (Y j) (Y i))).to_iff).trans inserted.symm)

theorem subset (hy : Census.State Y q) (i : Label) :
    DrawingCounts.neighbors Y i ⊆ Rank.neighbors q i :=
  fun j h => (neighbor q i j).mpr
    (hy.includes i j (DrawingCounts.mem_neighbors.mp h).1.symm (DrawingCounts.mem_neighbors.mp h).2)

theorem degree_card (q : ℕ) (i : Label) : (Rank.neighbors q i).card = Rank.degree q i :=
  calc
    _ = ∑ j, (edge q i j).toNat :=
      ((show (∑ j, (edge q i j).toNat) = ∑ j : Label, if edge q i j then 1 else 0 from
        sum_congr rfl fun j _ => by cases edge q i j <;> rfl).trans
          (by simp only [sum_boole,Nat.cast_id, Rank.neighbors])).symm
    _ = _ := (Rank.degree_eq q i).symm

theorem actual_size (hy : Census.State Y q) (i : Label) :
    (actual Y q i).card = Rank.degree q i - DrawingCounts.degree Y i :=
  (card_sdiff_of_subset (subset hy i)).trans
    (congrArg (· - DrawingCounts.degree Y i) (degree_card q i))

theorem recovered (hy : Census.State Y q) (i : Label) :
    Rank.degree q i - (actual Y q i).card = DrawingCounts.degree Y i :=
  have h : DrawingCounts.degree Y i ≤ Rank.degree q i :=
    (card_le_card (subset hy i)).trans_eq (degree_card q i)
  (congrArg (Rank.degree q i - ·) (actual_size hy i)).trans (Nat.sub_sub_self h)

theorem noFour (hy : Census.State Y q) (hh : j ∈ actual Y q i) : Rank.degree q j ≠ 4 :=
  let ⟨e,b⟩ := inserted.mp hh
  fun h =>
    have l : min (Rank.degree q i) (Rank.degree q j) = 4 :=
      (congrArg (min (Rank.degree q i)) h).trans (min_eq_right (hy.deg i).1)
    (lt_or_gt_of_ne (different e)).elim
      (fun lt => b.not_ge (hy.full i j lt e l))
      (fun gt => b.not_ge ((hy.full j i gt ((edge_swap _ _ _).trans e)
        ((min_comm _ _).trans l)).trans_eq (real_inner_comm _ _)))


theorem allowed_actual (hy : Census.State Y q) (hb : Compatible Y q) (i : Label) :
    allowed q i (actual Y q i) :=
  have he := recovered hy i
  have hm := actual_size hy i
  ⟨fun _ h => (mem_sdiff.mp h).1, fun _ h => noFour hy h,
   (hy.lower i).trans_eq he.symm, he.trans_le (hb.upper i),
   hm.trans_le ((hb.localBound i).trans_eq he.symm),
   fun h => hm.trans_le (hb.seven i (he.symm.trans h)),
   fun h => hm.trans_le (hb.six i (he.symm.trans h)),
   fun j hj k hk => Bool.eq_false_iff.mpr fun e =>
     (inserted.mp hk).2.not_ge (hy.independent i j k (inserted.mp hj).1
       (inserted.mp hk).1 e (inserted.mp hj).2)⟩

theorem extreme_actual (hy : Census.State Y q) :
    ∑ i, extreme q i (actual Y q i) = DrawingCounts.nDeg Y 4 + DrawingCounts.nDeg Y 7 :=
  calc
    _ = ∑ i, ((if DrawingCounts.degree Y i = 4 then 1 else 0) +
             (if DrawingCounts.degree Y i = 7 then 1 else 0) : ℕ) :=
      sum_congr rfl fun i _ =>
        by simp only [extreme, recovered hy, ite_or]
           split_ifs <;> omega
    _ = _ := by simp only [sum_add_distrib, sum_boole, Nat.cast_id, DrawingCounts.nDeg]


theorem ends_lower (hn : ¬ Census.Full Y q) : 2 ≤ ∑ i, (actual Y q i).card :=
  have hit : ∃ i j, j ∈ actual Y q i := Classical.byContradiction fun h =>
    hn fun i j e => le_of_not_gt (fun z => h ⟨i,j,inserted.mpr ⟨e,z⟩⟩)
  let ⟨i,j,hij⟩ := hit
  have ne := different (inserted.mp hij).1
  have a : 1 ≤ (actual Y q i).card := card_pos.mpr ⟨j,hij⟩
  have b : 1 ≤ (actual Y q j).card := card_pos.mpr ⟨i,reverse.mp hij⟩
  calc
    _ ≤ (actual Y q i).card + (actual Y q j).card := Nat.add_le_add a b
    _ = ∑ k ∈ ({i,j} : Finset Label), (actual Y q k).card := by simp [ne]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem admissible_stars (hy : Census.State Y q) (hb : Compatible Y q)
    (hn : ¬ Census.Full Y q) : Admissible q (actual Y q) :=
  ⟨allowed_actual hy hb, ends_lower hn,
   (sum_congr rfl fun i _ => actual_size hy i).trans_le hb.ends,
   (extreme_actual hy).trans_le hb.defect⟩

end T22.Price
