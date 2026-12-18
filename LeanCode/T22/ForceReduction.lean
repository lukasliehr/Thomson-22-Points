import T22.ForceMix

/-! Reduction of separation and the first incidence test to 14 closed boxes. -/
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace T22.Force
open DrawingCounts

def Cap (Y : Config) (b : ℝ) := ∀ i j, i ≠ j → gram Y i j < b
variable {Y : Config} {i j : Label} {l h d e : ℝ}

theorem point_nonpos (hy : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ 185.28753615)
    (hij : i ≠ j) (ht : gram Y i j ∈ Set.Icc l h)
    {w : AnchorWitness} (hw : w.completion l h) :
    (∑ k ∈ others i j, w.point (gram Y i j) (gram Y i k) (gram Y j k)) ≤ 0 :=
  (accum hy hs w hij).trans_le (by linarith only [hu, hw Y hy i j hij ht])

theorem row_reject (hy : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ 185.28753615)
    (hij : i ≠ j) (ht : gram Y i j ∈ Set.Icc l h)
    (w : Row l h d e) (H : Cap Y e)
    (extra : ∀ k ∈ others i j, gram Y i k ≤ d ∨ gram Y j k ≤ d) : False :=
  let ⟨a,b,ha,hb,hp⟩ := w
  let T := gram Y i j
  have low : 0 < ∑ k ∈ others i j, point a b l h T (gram Y i k) (gram Y j k) :=
    sum_pos (fun k hk => hp T ht _
      ⟨gram_neg_one hy i k, (H i k (Ne.symm (mem_erase.mp (mem_erase.mp hk).2).1)).le⟩ _
      ⟨gram_neg_one hy j k, (H j k (Ne.symm (mem_erase.mp hk).1)).le⟩ (extra k hk)
      (anchor_projection hy i j k).1 (anchor_projection hy i j k).2)
      (card_pos.mp (by rw [others_card hij]; decide))
  have a' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (point_nonpos hy hs hu hij ht ha)
  have b' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (point_nonpos hy hs hu hij ht hb)
  low.not_ge (by simpa only [point,mix,T,sum_add_distrib,← mul_sum] using add_nonpos a' b')

theorem lower (hy : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ 185.28753615)
    (w : Row l h h h) (H : Cap Y h) : Cap Y l :=
  fun i j hij => lt_of_not_ge fun hl =>
    row_reject hy hs hu hij ⟨hl,(H i j hij).le⟩ w H
      fun k hk => Or.inr (H j k (Ne.symm (mem_erase.mp hk).1)).le

theorem incidence (hy : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ 185.28753615)
    (H : Cap Y 0.795) (hij : i ≠ j) (ht : gram Y i j ∈ Set.Icc l h)
    (w : Row l h 0.475 0.795) : 1 ≤ common Y i j :=
  Nat.one_le_iff_ne_zero.mpr fun hn =>
    row_reject hy hs hu hij ht w H fun k hk =>
      if h : gram Y i k ≤ 0.475 then Or.inl h else
        Or.inr (le_of_not_gt fun h' =>
          have him : k ∈ neighbors Y i :=
            mem_neighbors.mpr ⟨(mem_erase.mp (mem_erase.mp hk).2).1, (lt_of_not_ge h).le⟩
          have hjm : k ∈ neighbors Y j :=
            mem_neighbors.mpr ⟨(mem_erase.mp hk).1,h'.le⟩
          (card_pos.mpr ⟨k,mem_inter.mpr ⟨him,hjm⟩⟩).ne' hn)

def One (Y : Config) := ∀ i j : Label, i ≠ j →
  gram Y i j ∈ Set.Icc (0.115:ℝ) 0.626 → 1 ≤ common Y i j
def Two (Y : Config) := ∀ i j : Label, i ≠ j →
  gram Y i j ∈ Set.Icc (0.435:ℝ) 0.515 → 2 ≤ common Y i j

theorem gaps_of (hcap : Cap Y 0.795) (hone : One Y) (htwo : Two Y) : Drawing.Gaps Y :=
  ⟨hcap, hone, htwo⟩

end T22.Force
