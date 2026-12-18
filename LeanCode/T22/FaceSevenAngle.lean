import T22.FaceSevenOrder

/-! Subtracting a quarter of each signed Delaunay correction preserves
the upper angle budget. The two neighboring faces on each inserted
spoke are both counted before passing to the unordered link. -/
noncomputable section
namespace T22.Seven
open Rank.Labels Finset Strong
open Rank (Label)
open Rank.TripleSum (gram)
open scoped RealInnerProductSpace

open Price.Chart Real
variable {Y : Config} {q : ℕ} {k i j : Label} {σ : Equiv.Perm Label}

def cost (Y : Config) (k i j : Label) : ℝ :=
  if ⟪Y k,Y i⟫ < 0.475 then excess (Y k) (Y i) (Y j) / 4 else 0

def marked (Y : Config) (k i j : Label) :=
  corner Y i j k - (cost Y k i j + cost Y k j i)

theorem marked_swap (Y : Config) (k i j : Label) : marked Y k i j = marked Y k j i :=
  by simp only [marked,corner,angle,real_inner_comm (Y j) (Y i),mul_comm,add_comm]

theorem marked_eq (s : Census.State Y q) (h : face q k i j = true) :
    marked Y k i j = sector (gram Y k i) (gram Y k j) (gram Y i j) := by
  obtain ⟨⟨a,b⟩,c⟩ : (edge q k i = true ∧ edge q k j = true) ∧ edge q i j = true := by
    simpa only [face,Bool.and_eq_true] using h
  simp only [marked,sector,cost,corner,gram,excess,real_inner_comm (Y k) (Y i),
    real_inner_comm (Y k) (Y j),real_inner_comm (Y j) (Y i)]
  by_cases d : ⟪Y k,Y i⟫ < 0.475
  · have e := s.independent k i j a b c d
    simp only [if_pos d,if_neg e.not_gt,add_zero]
  simp only [if_neg d,zero_add]

theorem paid (s : Census.State Y q) (f : Price.Fan Y q) (k : Label) :
    0 ≤ ∑ i, ∑ j, if face q k i j then cost Y k i j else 0 :=
  sum_nonneg fun i _ =>
    if e : edge q k i = true then
      if t : ⟪Y k,Y i⟫ < 0.475 then
        by simpa only [cost,if_pos t,sum_div,ite_div,zero_div] using
          div_nonneg (delaunay s f e t) (show (0:ℝ) ≤ 4 by norm_num)
      else by simp [cost,t]
    else by simp [face,e]

theorem marked_bound (s : Census.State Y q) (f : Price.Fan Y q) (k : Label) :
    (∑ i, ∑ j, if face q k i j then marked Y k i j else 0) ≤ 4 * π := by
  have h : (∑ i, ∑ j, if face q k i j then corner Y i j k else 0) = 4 * π := by
    simpa only [cyclic_face q k] using Price.Fan.angle_sum s f k
  have a := paid s f k
  have b : 0 ≤ ∑ i, ∑ j, if face q k i j then cost Y k j i else 0 := by
    rw [sum_comm]
    simpa only [Strong.Polar.face_flip q k] using a
  have eq (i j) : (if face q k i j then marked Y k i j else 0) =
      (if face q k i j then corner Y i j k else 0) -
      ((if face q k i j then cost Y k i j else 0) + (if face q k i j then cost Y k j i else 0)) :=
    by unfold marked;split <;> simp
  simp only [eq,sum_add_distrib,sum_sub_distrib,h]
  exact sub_le_self _ (add_nonneg a b)

namespace Ordered
variable (o : Ordered q k σ)
include o

theorem total (s : Census.State Y q) (f : Price.Fan Y q) :
    (∑ p ∈ links, if edge q (σ p.1) (σ p.2) then
      sector (u (Y ∘ σ) p.1) (u (Y ∘ σ) p.2) (gram (Y ∘ σ) p.1 p.2) else 0) ≤ 2*π := by
  have eq : (∑ p ∈ links, if edge q (σ p.1) (σ p.2) then
      sector (u (Y ∘ σ) p.1) (u (Y ∘ σ) p.2) (gram (Y ∘ σ) p.1 p.2) else 0) =
      ∑ p ∈ links, if edge q (σ p.1) (σ p.2) then marked Y k (σ p.1) (σ p.2) else 0 := by
    refine sum_congr rfl ?_
    rintro ⟨i,j⟩ h
    obtain ⟨_,hi,hj⟩ := mem_links.mp h
    split
    · rename_i e
      rw [marked_eq s (o.face_iff.mpr ⟨hi,hj,e⟩)]
      simp only [u,gram,Function.comp_apply,o.first]
    rfl
  rw [eq]
  have a := (o.twice (marked Y k) (marked_swap Y k)).trans_le (marked_bound s f k)
  linarith only [a]

end Ordered
end T22.Seven
