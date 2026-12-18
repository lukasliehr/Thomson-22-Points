import CAP.Wsos.Cheb
import T22.MomentTaylor
import T22.RankEnergy

/-! Project the degree-99 expression to any smaller Chebyshev basis
(in particular degrees 19 and 17). The discarded tail is bounded by
replacing each omitted Tⱼ by -1 before forming a linear combination.
The shift recurrence has the binomial weights of the .qx readers. -/
noncomputable section
namespace T22.Moment
open CAP.Wsos
open scoped RealInnerProductSpace

def down : ℕ → ℕ
  | 0 => 1
  | j+1 => j

def lift (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,j => v j
  | n+1,j => (lift v n (j+1) + lift v n (down j)) / 2

theorem shift (x : ℝ) : ∀ j, (tV x (j+1) + tV x (down j))/2 = x*tV x j
  | 0 => by simp [down,tV]
  | j+1 => by rw [down, tV]; ring

theorem lift_eq (x : ℝ) : ∀ n j, lift (tV x) n j = x^n * tV x j
  | 0,j => by simp [lift]
  | n+1,j =>
    calc
      _ = x^n * ((tV x (j+1) + tV x (down j))/2) := by
        rw [lift, lift_eq x n (j+1), lift_eq x n (down j), mul_div_assoc', mul_add]
      _ = _ := by rw [shift, pow_succ, mul_assoc]

theorem lift_le {v w : ℕ → ℝ} (h : ∀ j, v j ≤ w j) :
    ∀ n j, lift v n j ≤ lift w n j
  | 0,j => h j
  | n+1,j => div_le_div_of_nonneg_right
      (add_le_add (lift_le h n (j+1)) (lift_le h n (down j))) zero_le_two

def truncated (x : ℝ) (d j : ℕ) : ℝ := if j ≤ d then tV x j else -1

theorem power_lower {x : ℝ} (hx : |x| ≤ 1) (d n : ℕ) :
    lift (truncated x d) n 0 ≤ x^n :=
  have h (j : ℕ) : truncated x d j ≤ tV x j :=
    if a : j ≤ d then by simp [truncated,a]
    else by simpa [truncated,a] using (abs_le.mp (abs_tV_le hx j)).1
  (lift_le h n 0).trans_eq ((lift_eq x n 0).trans (by simp [tV]))

def approx (a x : ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => approx a x d n + (coeff (n+1)*a^(n+1)) * lift (truncated x d) (n+1) 0

theorem approx_le {a x : ℝ} (ha : 0 ≤ a) (hx : |x| ≤ 1) (d : ℕ) :
    ∀ n, approx a x d n ≤ partialSum n (a*x)
  | 0 => le_rfl
  | n+1 =>
    have h := mul_le_mul_of_nonneg_left (power_lower hx d (n+1))
      (mul_nonneg (coeff_pos (n+1)).le (pow_nonneg ha (n+1)))
    (add_le_add (approx_le ha hx d n) h).trans_eq
      (by rw [partialSum, mul_pow, ← mul_assoc])

def Box.price (b : Box) (d : ℕ) (t : ℝ) :=
  b.c * approx b.ratio (b.norm t) d 99

theorem Box.price_le (b : Box) {t : ℝ} (h : t ∈ Set.Icc b.lo b.hi) (d : ℕ) :
    b.price d t ≤ (Real.sqrt (2-2*t))⁻¹ :=
  (mul_le_mul_of_nonneg_left (approx_le b.ratio_pos.le (b.norm_le h) d 99) b.positive).trans
    (b.minorant h)

abbrev Vertex := Fin 22
abbrev Domain := Vertex → Vertex → Box

def Covered (I : Domain) (Y : Config) :=
  ∀ i j, i < j → ⟪Y i,Y j⟫ ∈ Set.Icc (I i j).lo (I i j).hi

def totalPrice (I : Domain) (d : ℕ) (Y : Config) :=
  Rank.pairs (fun i j => (I i j).price d ⟪Y i,Y j⟫)

theorem price_lower {I : Domain} {Y : Config} (hy : admissible Y)
    (h : Covered I Y) (d : ℕ) : totalPrice I d Y ≤ energy Y :=
  have eq (i j : Vertex) : Real.sqrt (2-2*⟪Y i,Y j⟫) = ‖Y i-Y j‖ :=
    calc
      _ = Real.sqrt (‖Y i-Y j‖^2) := congrArg Real.sqrt
        (by rw [norm_sub_sq_real,hy.2 i,hy.2 j]; ring)
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  Rank.pairs_mono (p := fun i j => ‖Y i-Y j‖⁻¹)
    fun i j hij => ((I i j).price_le (h i j hij) d).trans_eq (congrArg Inv.inv (eq i j))

end T22.Moment
