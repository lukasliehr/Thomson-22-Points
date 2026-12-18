import T22.RankLegendre

/-! Conversion to factorial conventions and the standard Legendre recurrence. -/
noncomputable section
namespace T22.Rank.Zonal
open Finset

def fact (n : ℕ) : ℝ := n.factorial

theorem fact_pos (n : ℕ) : 0 < fact n := Nat.cast_pos.mpr (Nat.factorial_pos _)
theorem fact_zero : fact 0 = 1 := by simp [fact]
theorem fact_step (n : ℕ) : fact (n+1) = (n+1 : ℝ)*fact n := by
  simp only [fact, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

theorem fact_down {n k : ℕ} (h : k < n) :
    ((n:ℝ)-k) * fact (n-(k+1)) = fact (n-k) :=
  let e : n-k = n-(k+1)+1 := by omega
  let t := (fact_step (n-(k+1))).symm
  by simpa only [← Nat.cast_add_one, ← e, Nat.cast_sub h.le] using t

theorem fact_top {n : ℕ} : ∀ k, k ≤ n →
    top n k * 2^k * fact k * fact (n-k) = fact (n+k)
  | 0, _ => by simp [top, fact_zero]
  | k+1, h =>
    let ih := fact_top k (Nat.le_of_succ_le h)
    calc
      _ = top n k * μ n k * 2^k * fact k * fact (n-(k+1)) := by
        rw [fact_step, pow_succ, top, prod_range_succ, top]
        field_simp
      _ = (n+(k:ℝ)+1) * fact (n+k) := by
        rw [← ih, μ, ← fact_down h]
        ring
      _ = _ := by rw [← Nat.add_assoc, fact_step, Nat.cast_add]

theorem fact_coef {n : ℕ} : ∀ k, k ≤ n → coef n k * fact (n+k) = fact (n-k)
  | 0, _ => by simp [coef]
  | k+1, h =>
    let ih := fact_coef k (Nat.le_of_succ_le h)
    mul_left_cancel₀ (sub_pos.mpr (Nat.cast_lt.mpr (show k < n from h)) : 0 < (n:ℝ)-k).ne'
      (calc
        _ = (coef n (k+1) * μ n k) * fact (n+k) := by
          rw [← Nat.add_assoc, fact_step, μ, Nat.cast_add]
          ring
        _ = _ := by rw [coef_step h, ih, fact_down h])

theorem top_succ (n : ℕ) : top (n+1) (n+1) = (2*n+1:ℝ) * top n n :=
  let eq (j : ℕ) : top j j * 2^j * fact j = fact (j+j) := by
    simpa only [Nat.sub_self, fact_zero, mul_one] using fact_top j (le_refl j)
  mul_right_cancel₀ (show (2:ℝ)^(n+1) * fact (n+1) ≠ 0 from
    (mul_pos (by positivity) (fact_pos _)).ne') (by
    rw [← mul_assoc, eq, show n+1+(n+1) = n+n+1+1 by omega,
      fact_step, fact_step (n+n), ← eq, fact_step n, pow_succ]
    push_cast
    ring)

def Raise (n k : ℕ) (x : ℝ) : Prop :=
  D (n+1) (k+1) x = ((n:ℝ)+k+1) * D n k x + x * D n (k+1) x

theorem raise_top (n : ℕ) (x : ℝ) : Raise n n x := by
  simp [Raise, D_eq_top, D_hi (Nat.lt_succ_self n), top_succ, two_mul]

theorem raise_hi (n : ℕ) (x : ℝ) : Raise n (n+1) x := by
  simp [Raise, D_hi (Nat.lt_succ_self (n+1)), D_hi (Nat.lt_succ_self n),
    D_hi (show n < n+1+1 by omega)]

set_option maxHeartbeats 800000 in
theorem raise_step {n k : ℕ} (h : k < n) (x : ℝ) (ha : Raise n (k+1) x)
    (hb : Raise n (k+2) x) : Raise n k x :=
  let hk : k+1 < n+1 := Nat.succ_lt_succ h
  let μp := μ_pos hk
  let e := D_rec hk.le x
  let ha' : D (n+1) (k+2) x = ((n:ℝ)+(k+1:ℕ)+1)*D n (k+1) x + x * D n (k+2) x := ha
  let hb' : D (n+1) (k+2+1) x = ((n:ℝ)+(k+2:ℕ)+1)*D n (k+2) x + x * D n (k+2+1) x := hb
  let f := D_rec h.le x
  let g := D_rec (show k+1 ≤ n from h) x
  show D (n+1) (k+1) x = _ from
    mul_left_cancel₀ μp.ne' (by
      linear_combination (norm := (simp only [μ, show k+1+1=k+2 from rfl,
        show k+1+2=k+2+1 from rfl, ha', hb', Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring))
        e - ((n:ℝ)+k+3)*f - x*g)

theorem raise_eq {n k : ℕ} (h : k ≤ n) (x : ℝ) : Raise n k x :=
  (Nat.decreasingInduction (motive := fun j _ => Raise n j x ∧ Raise n (j+1) x)
    (fun _ hj ih => ⟨raise_step hj x ih.1 ih.2, ih.1⟩)
    ⟨raise_top n x, raise_hi n x⟩ h).1

theorem D_first (n : ℕ) (x : ℝ) :
    D (n+1) 1 x = ((n:ℝ)+1) * P n x + x * D n 1 x := by
  simpa only [Raise, Nat.cast_zero, add_zero, P] using raise_eq (Nat.zero_le n) x

theorem D_second (n : ℕ) (x : ℝ) :
    D (n+1) 2 x = ((n:ℝ)+2) * D n 1 x + x * D n 2 x :=
  let h : Raise n 1 x :=
    (Nat.eq_zero_or_pos n).elim (fun e => e.symm ▸ raise_hi 0 x) (fun h => raise_eq h x)
  by simpa only [Raise, Nat.cast_one, add_assoc, one_add_one_eq_two] using h

theorem P_up (n : ℕ) (x : ℝ) :
    ((n:ℝ)+1) * P (n+1) x = ((n:ℝ)+1)*x*P n x - (1-x^2)*D n 1 x :=
  mul_left_cancel₀ (show ((n:ℝ)+2) ≠ 0 by positivity) (by
    linear_combination (norm := (simp only [D_first n, D_second n, P, μ, Nat.cast_add,
      Nat.cast_one, Nat.cast_zero]; ring))
      D_rec (Nat.zero_le (n+1)) x - x * D_rec (Nat.zero_le n) x)

theorem P_down (n : ℕ) (x : ℝ) :
    (1-x^2)*D (n+1) 1 x = ((n:ℝ)+1) * (P n x - x * P (n+1) x) := by
  linear_combination (1-x^2)*D_first n x + x*P_up n x

theorem P_zero (x : ℝ) : P 0 x = 1 := (D_eq_top 0 x).trans (prod_range_zero _)

theorem P_first (x : ℝ) : P 1 x = x := by
  simpa only [Nat.cast_zero, zero_add, one_mul, P_zero, mul_one, D_hi (show 0 < 1 by decide),
    mul_zero, sub_zero] using P_up 0 x

/-- The three-term recurrence used by the exact table generator. -/
theorem legendre_rec (n : ℕ) (x : ℝ) :
    ((n:ℝ)+2) * P (n+2) x = (2*n+3:ℝ)*x*P (n+1) x - ((n:ℝ)+1)*P n x := by
  linear_combination (norm := (simp only [Nat.cast_add, Nat.cast_one]; ring))
    P_up (n+1) x - P_down n x

