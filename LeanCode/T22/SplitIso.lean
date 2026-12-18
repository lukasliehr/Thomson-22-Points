import T22.SplitProof
import T22.Transport
import T22.RankTable
import T22.Pools

/-! Relabelling invariance of the exact signed scalar filter.
Changing representatives does not change its tie behaviour. -/
noncomputable section
namespace T22.Split
open Rank Rank.Labels Rank.Scalar Finset
open Drawing (Atlas Eligible)
open Layers

variable {q g : ℕ} {σ : Equiv.Perm Vertex}

theorem symm_entry (q : ℕ) (i j : Label) : entry q i j = entry q j i :=
  congrArg scores (by rw [kind, kind, edge_swap q i j, min_comm, max_comm, common_swap q i j])

theorem entry_iso (h : Census.Iso q g σ) (i j : Label) : entry g i j = entry q (σ i) (σ j) :=
  congrArg scores (by rw [kind, kind, h i j, h.deg, h.deg, h.count])

theorem twice (q : ℕ) :
    2 * pairs (entry q) = ∑ i, ∑ j, if i = j then 0 else entry q i j :=
  let f := fun i j => if i < j then entry q i j else 0
  have e (i j) : f i j + f j i = if i = j then 0 else entry q i j :=
    (lt_trichotomy i j).elim
      (fun h => by simp [f,h,h.ne,h.not_gt])
      (fun h => h.elim (fun s => by simp [f,s])
        (fun h => by simp [f,h,h.ne',h.not_gt,symm_entry q j i]))
  calc
    _ = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i :=
      (two_mul _).trans (congrArg (pairs (entry q) + ·) (sum_comm (f := f)))
    _ = ∑ i, ∑ j, (f i j + f j i) := by simp only [sum_add_distrib]
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j

theorem score_iso (h : Census.Iso q g σ) : net g = net q :=
  let f := fun i j => if i = j then 0 else entry q i j
  have e : 2 * pairs (entry g) = 2 * pairs (entry q) :=
    calc
      _ = ∑ i, ∑ j, f (σ i) (σ j) :=
        (twice g).trans (by simp only [f,σ.injective.eq_iff,entry_iso h])
      _ = ∑ i, ∑ j, f (σ i) j :=
        sum_congr rfl fun i _ => Equiv.sum_comp σ (f (σ i))
      _ = ∑ i, ∑ j, f i j := Equiv.sum_comp σ (fun i => ∑ j, f i j)
      _ = _ := (twice q).symm
  (net_eq g).trans ((congrArg ((-14304781:ℤ) + ·)
    (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) e)).trans (net_eq q).symm)

/-- Only the final layer uses the degree and signed-score filter. -/
structure Survives (g : ℕ) : Prop where
  grade : ∀ i, degree g i ≤ 10
  four : (univ.filter fun i => degree g i = 4).card ≤ 5
  defect : (univ.filter fun i => degree g i = 4).card + (∑ i, (degree g i - 6)) ≤ 17
  sign : net g ≤ 0

theorem counts {f t : Vertex → ℕ} (d : ∀ i, f i = t (σ i)) :
    (univ.filter fun i => f i = 4).card = (univ.filter fun i => t i = 4).card ∧
      (∑ i, (f i - 6)) = ∑ i, (t i - 6) :=
  ⟨card_bij (fun i _ => σ i)
      (fun i hi => mem_filter.mpr ⟨mem_univ _,(d i).symm.trans (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ e => σ.injective e)
      (fun j hj => ⟨σ.symm j,mem_filter.mpr ⟨mem_univ _,(d _).trans
        ((congrArg t (σ.apply_symm_apply j)).trans (mem_filter.mp hj).2)⟩,σ.apply_symm_apply _⟩),
   by simpa only [d] using Equiv.sum_comp σ (fun i => t i - 6)⟩

theorem survives {T : Atlas} (elig : Eligible T q) (hs : net q ≤ 0)
    (h : Census.Iso q g σ) : Survives g :=
  have d (i) : degree g i = T.degree (σ i) := (h.deg i).trans (elig.encode.degree (σ i))
  have ⟨f,u⟩ := counts (σ := σ) (f := Rank.degree g) (t := T.degree) d
  ⟨fun i => (d i).trans_le (elig.deg _).2,f.trans_le elig.four,
    (congrArg₂ (· + ·) f u).trans_le elig.defect,(score_iso h).trans_le hs⟩

end T22.Split
