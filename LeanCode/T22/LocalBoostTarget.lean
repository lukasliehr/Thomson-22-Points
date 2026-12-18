import T22.LocalBoostArithmetic

/-! # Identification of the packed target with the Lean4CAP matrix -/
namespace T22.Boost
open CAP CAP.PSD
noncomputable section

variable (n rows : ℕ)

def packParam := (⟨n, 100, 42, 42, 40, 45, 8⟩ : Params)
def packedG : Matrix (Fin n) (Fin n) ℝ := (gram (packParam n) rows).map (Int.cast : ℤ → ℝ)

theorem offset_eq (r : Nat) : offset n r = triOff n r := by
  induction r with
  | zero => exact (triOff_zero _).symm
  | succ r ih => exact (congrArg (· + (n - r)) ih).trans (triOff_succ _ _).symm

theorem packedEntry_eq (r c : Nat) : packedEntry n rows r c = triEnt 100 n rows r (c-r) :=
  congrArg (fun n => slot 100 rows (n + (c-r))) (offset_eq n r)

theorem data_cast (r c : Nat) :
    (dataEntry (packParam n) rows r c : ℝ) = (packedEntry n rows r c : ℝ) - 2199023255552 :=
  calc
    _ = (((triEnt 100 n rows r (c-r) : ℤ) - 2 ^ 41 : ℤ) : ℝ) := rfl
    _ = _ := by norm_num [packedEntry_eq]

theorem raw_eq (r c : Fin n) :
    (raw n rows r c : ℝ) - 2199023255552 =
      if c < r then (dataEntry (packParam n) rows c r : ℝ) else (dataEntry (packParam n) rows r c : ℝ) := by
  simp only [raw, Nat.blt_eq, ← Fin.lt_def, data_cast, apply_ite Nat.cast, ite_sub]

theorem target_cast (r c : Fin n) :
    ((target n rows r c).1:ℝ) - bias =
      ((raw n rows r c:ℝ) - 2199023255552) * (factorScale r c:ℝ) :=
  have hs : 2199023255552 * factorScale r c ≤ bias := by
    unfold factorScale; split <;> decide
  calc
    _ = (((bias - 2199023255552 * factorScale r c + raw n rows r c * factorScale r c : ℕ) : ℝ) - ↑bias) := rfl
    _ = _ := by
      rw [Nat.cast_add, Nat.cast_sub hs, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring

theorem target_G (r c : Fin n) :
    ((target n rows r c).1:ℝ) - bias = packedG n rows r c * 2^18 := by
  have Gentry : packedG n rows r c = ((if r = c then 2 * dataEntry (packParam n) rows r r
    else if r < c then dataEntry (packParam n) rows r c else dataEntry (packParam n) rows c r : ℤ) : ℝ) := rfl
  rw [Gentry, target_cast, raw_eq]
  rcases lt_trichotomy r c with lt | eq | gt
  · norm_num [lt, lt.ne, lt.not_gt, factorScale, Nat.beq_eq, ← Fin.ext_iff]
  · subst c
    norm_num [factorScale, Nat.beq_eq]
    ring
  · norm_num [gt, gt.ne', gt.not_gt, factorScale, Nat.beq_eq, ← Fin.ext_iff]

theorem entry_distance {r c : Fin n} {x : ℝ} {z : Ball}
    (hx : E z x) (hc : contain z (target n rows r c) = true) :
    |x - packedG n rows r c / 2^30| ≤ 1 / 2^23 :=
  have h₀ : |x * 2^48 - (((target n rows r c).1:ℝ) - bias)| ≤ (↑(33554432:ℕ):ℝ) :=
    eContain hx hc rfl
  have h₁ : |x * 2^48 - packedG n rows r c * 2^18| ≤ 33554432 := by
    simpa only [target_G, Nat.cast_ofNat] using h₀
  abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1], by linarith only [(abs_le.mp h₁).2]⟩

end
end T22.Boost


