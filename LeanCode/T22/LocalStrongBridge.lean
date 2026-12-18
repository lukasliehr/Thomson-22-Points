import T22.LocalStrongDomain
import T22.LocalStrongGram

/-! Seven Gram columns, with a common meaning for the angular and
ordinary forests. An input is a sequence of rows of 22 signed 16-bit
entries, each entered with a bias of 32768. -/
namespace T22.Packed.Fast
open CAP Finset Rank
open scoped RealInnerProductSpace
noncomputable section

structure Bank where
  offset : Fin 7 → ℕ
  width : Fin 7 → ℕ
  valid : ∀ k, width k ≤ 22

def sieve : Bank :=
  ⟨![0,12,17,22,25,28,32], ![12,5,5,3,3,4,4], by decide +kernel⟩

def angular : Bank :=
  ⟨![0,19,33,42,49,54,58], ![19,14,9,7,5,4,3], by decide +kernel⟩

namespace Bank
variable (R : Bank) (n : ℕ)

def factors : Factors 7 where
  rank := R.width
  row k r i := (slot 16 n ((R.offset k + r.val)*22+i.val) : ℤ) - 32768

def G (k : Fin 7) := biasedGram n (R.offset k) (R.width k)

def atPair (i j : Label) (k : Fin 7) :=
  slot 40 (R.G n k) (i.val + 23*j.val)

theorem atPair_cast (i j : Label) (k : Fin 7) :
    (R.atPair n i j k : ℤ) = 34359738368 + gram (R.factors n) k i j :=
  gram_cast (R.valid k) i j

theorem trace_cast (k : Fin 7) :
    (diag (R.G n k) : ℤ) = 22*34359738368 + ∑ i, gram (R.factors n) k i i := by
  simpa only [G,gram,factors,sq] using! diag_cast (n := n) (s := R.offset k) (R.valid k)

def diagonals :=
  s7 (diag (R.G n 0)) (diag (R.G n 1)) (diag (R.G n 2)) (diag (R.G n 3))
    (diag (R.G n 4)) (diag (R.G n 5)) (diag (R.G n 6))

theorem diag_total : (R.diagonals n : ℤ) = 7*22*34359738368 + traceZ (R.factors n) :=
  have he : traceZ (R.factors n) = ∑ k, ∑ i, gram (R.factors n) k i i := sum_comm
  by
    rw [he,diagonals,s7_eq]
    simp only [Nat.cast_add,trace_cast]
    rw [show ∀ f : Fin 7 → ℤ, ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) from by intro f; simp [Fin.sum_univ_succ]]
    ring

def pair (m t : ℕ) (i j : Label) (l u h : ℕ) : ℕ :=
  let x := R.atPair n i j
  contribution m (Bern.cols m t) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) l u h

private theorem vec_eq (x : Fin 7 → ℕ) :
    ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] = x := by
  funext k
  fin_cases k <;> rfl

theorem pair_bound {m t : ℕ} {Y : Config} (hy : admissible Y) (i j : Label)
    {l u h : ℕ} (hm : m = 32 ∨ m = 64) (ht : t < 9)
    (hl : Bern.grid m t l ≤ ‖Y i-Y j‖) (hu : ‖Y i-Y j‖ ≤ Bern.grid m t u)
    (ok : R.pair n m t i j l u h < bad) :
    (R.pair n m t i j l u h : ℝ) - (2^62 + 2^34) ≤
      2^56 * ‖Y i-Y j‖⁻¹ - 2^27 * Rank.charge (R.factors n) Y i j :=
  let x := R.atPair n i j
  have h := Bern.contribution_bound (a := x 0) (b := x 1) (c := x 2)
    (d := x 3) (e := x 4) (f := x 5) (g := x 6) hm ht hl hu ok
  have hc : 1 - ‖Y i-Y j‖^2/2 = ⟪Y i,Y j⟫ := by
    rw [norm_sub_sq_real,hy.2,hy.2]; ring
  have he (k : Fin 7) : (x k : ℝ) - 34359738368 =
      (gram (R.factors n) k i j : ℝ) :=
    sub_eq_iff_eq_add'.mpr (by exact_mod_cast R.atPair_cast n i j k)
  by simpa only [vec_eq x,he,hc,Rank.charge] using! h

end Bank
end
end T22.Packed.Fast
