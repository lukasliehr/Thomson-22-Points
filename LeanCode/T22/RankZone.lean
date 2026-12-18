import T22.RankEnergy
import CAP.Wsos.RootedSum

/-! Zonal positivity for the scalar and labelled comparisons. -/
namespace T22.Rank

open scoped BigOperators RealInnerProductSpace
open Finset CAP.Wsos

noncomputable section



/-- Normalization of Lean4CAP's factorial-scaled zonal kernel. -/
def leg (k : ℕ) (t : ℝ) := qV t 1 k / k.factorial

theorem leg_one (k : ℕ) : leg k 1 = 1 :=
  let h : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  let hq : qV (1 : ℝ) 1 k = k.factorial := by simpa using (qV_sq (1 : ℝ) k)
  by rw [leg, hq, div_self h]

theorem inner_xyz (x y : V) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem unit_xyz {x : V} (hx : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  simpa only [inner_xyz, ← sq, hx, one_pow] using (real_inner_self_eq_norm_sq x)

variable {Y : Config}

theorem zonal_nonneg (hy : admissible Y) {k : ℕ} (hk : k ≤ 8) (a : Label → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * leg k ⟪Y i, Y j⟫ :=
  let hq : 0 ≤ ∑ i, ∑ j, a i * a j * qV ⟪Y i,Y j⟫ 1 k :=
    by simpa only [inner_xyz, unit_xyz (hy.2 _), one_mul] using
      qV_quad_nonneg k hk a (fun i => Y i 0) (fun i => Y i 1) (fun i => Y i 2)
  by simpa only [leg, mul_div_assoc, sum_div] using
    div_nonneg hq (Nat.cast_nonneg (α := ℝ) k.factorial)

structure Factors (L : ℕ) where
  rank : Fin L → ℕ
  row : ∀ k, Fin (rank k) → Label → ℤ

variable {L : ℕ}

def gram (F : Factors L) (k : Fin L) (i j : Label) : ℤ :=
  ∑ r, F.row k r i * F.row k r j

def traceZ (F : Factors L) : ℤ := ∑ i, ∑ k, gram F k i i

def charge (F : Factors L) (Y : Config) (i j : Label) : ℝ :=
  ∑ k, (gram F k i j : ℝ) * leg (k.val + 1) ⟪Y i,Y j⟫

theorem charge_symm (F : Factors L) (Y : Config) (i j : Label) :
    charge F Y i j = charge F Y j i :=
  sum_congr rfl fun k _ => by simp [gram, mul_comm, real_inner_comm (Y i) (Y j)]

theorem charge_diag (F : Factors L) (hy : admissible Y) :
    ∑ i, charge F Y i i = (traceZ F : ℝ) := by
  simp [charge, traceZ, hy.2, leg_one]

theorem rotate_sum {α : Type} [Fintype α] (f : Label → Label → α → ℝ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k :=
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem gram_nonneg (F : Factors L) (hy : admissible Y) (hL : L ≤ 8) (k : Fin L) :
    0 ≤ ∑ i, ∑ j, (gram F k i j : ℝ) * leg (k.val + 1) ⟪Y i,Y j⟫ := by
  simp only [gram, Int.cast_sum, Int.cast_mul, sum_mul]
  rw [rotate_sum]
  exact sum_nonneg fun r _ => zonal_nonneg hy (k := k.val + 1) (by omega) (fun i => F.row k r i)

theorem charge_nonneg (F : Factors L) (hy : admissible Y) (hL : L ≤ 8) :
    0 ≤ ∑ i, ∑ j, charge F Y i j := by
  unfold charge
  rw [rotate_sum]
  exact sum_nonneg fun k _ => gram_nonneg F hy hL k

theorem zonal_trace (F : Factors L) (hy : admissible Y) (hL : L ≤ 8) :
    0 ≤ (traceZ F : ℝ) + 2 * pairs (charge F Y) :=
  by simpa only [split_sum _ (charge_symm F Y), charge_diag F hy] using charge_nonneg F hy hL

end
end T22.Rank
