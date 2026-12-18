import T22.LocalStrongRows
import T22.LocalStrongFastBlock

/-! Fully checked bounds on any union of consecutive chord subintervals.
The input to each call is seven signed Gram coefficients offset by 2^35
and one proposed minimizing position relative to the selected rows. -/
namespace T22.Packed.Bern
open Finset
noncomputable section

variable {m t : ℕ}

theorem Good.column (h : Good m t) (k : Key) :
    columnOK (m*16) (cols m t (lookup k)) = true :=
  h.aligned ⟨lookup k, key_bound k⟩

theorem Good.budget (h : Good m t) {w : Key → ℤ} (hw : ∑ k, |w k| < 2^34) :
    Budget (m*16) (coeffs (cols m t)) w :=
  ⟨fun _ hj k => column_bound (h.column k) hj, hw⟩

theorem Good.evaluate (h : Good m t) (w : Key → ℤ) :
    Fast.fieldSum m (cols m t) w = combined (m*16) (coeffs (cols m t)) w :=
  congrArg (2^62 * (CAP.ones 64 (m*16) : ℤ) + ·) <| sum_congr rfl fun k _ =>
    congrArg (w k * ·) (column_sum (h.column k))

theorem Good.nonneg (h : Good m t) {w : Key → ℤ} (hw : ∑ k, |w k| < 2^34) :
    0 ≤ Fast.fieldSum m (cols m t) w :=
  le_trans (Nat.cast_nonneg _) ((h.evaluate w).trans (combined_eq (h.budget hw))).ge

theorem contribution_real {a b c d e f g lo hi hint : ℕ} {r : ℝ}
    (hm : m = 32 ∨ m = 64) (ht : t < 9)
    (hl : grid m t lo ≤ r) (hu : r ≤ grid m t hi)
    (h : Fast.contribution m (cols m t) a b c d e f g lo hi hint < Fast.bad) :
    ((Fast.contribution m (cols m t) a b c d e f g lo hi hint : ℤ) - Fast.priceOffset : ℤ) ≤
      (2^26 * ∑ k, (Fast.weight a b c d e f g k : ℝ) * ratios 7 r k : ℝ) :=
  let ok := good hm ht
  let w := Fast.weight a b c d e f g
  let ⟨hlu,hhi,hw,hrow,he⟩ := Fast.contribution_sound h ok.nonneg
  let ⟨p⟩ := rows_sound ok.verified lo hi hhi hlu hl hu
  have eq : Fast.fieldSum m (cols m t) w = combined (m*16) (coeffs (cols m t)) w := ok.evaluate w
  by
    rw [eq] at hrow he
    rw [he]
    exact point_bound p (ok.budget hw) hrow

theorem contribution_bound {a b c d e f g lo hi hint : ℕ} {r : ℝ}
    (hm : m = 32 ∨ m = 64) (ht : t < 9)
    (hl : grid m t lo ≤ r) (hu : r ≤ grid m t hi)
    (h : Fast.contribution m (cols m t) a b c d e f g lo hi hint < Fast.bad) :
    (Fast.contribution m (cols m t) a b c d e f g lo hi hint : ℝ) - (2^62 + 2^34) ≤
      2^56 * r⁻¹ - 2^27 * (∑ k : Fin 7, ((![a,b,c,d,e,f,g] k : ℕ) - (34359738368:ℝ))
        * Rank.leg (k.val+1) (1 - r^2/2)) :=
  have hb := contribution_real hm ht hl hu h
  have hw (k : Fin 7) : (Fast.weight a b c d e f g (some k) : ℝ) =
      (↑(![a,b,c,d,e,f,g] k):ℝ) - 34359738368 := by
    fin_cases k <;> norm_num [Fast.weight]
  have he : (Fast.weight a b c d e f g none : ℝ) = 2^30 := by norm_num [Fast.weight]
  by
    rw [Fintype.sum_option] at hb
    simp only [hw,he, ratios, Fast.priceOffset, Int.cast_sub,Int.cast_natCast,
      Int.cast_add,Int.cast_pow,Int.cast_ofNat] at hb
    have eq (k : Fin 7) : (((![a,b,c,d,e,f,g] k:ℕ):ℝ)-34359738368) *
        (-2 * Rank.leg (k.val+1) (1-r^2/2)) = -2 *
        ((((![a,b,c,d,e,f,g] k:ℕ):ℝ)-34359738368) * Rank.leg (k.val+1) (1-r^2/2)) := by ring
    simp only [eq, ← mul_sum] at hb
    linarith only [hb]

end
end T22.Packed.Bern
