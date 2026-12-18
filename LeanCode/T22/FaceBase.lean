import T22.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer approximations for every allowed candidate parameter

The common scale is 10000. Each coordinate is within one unit of its
tabulated value. The same bound covers the full interval of parameters.
-/


noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace T22.Face

abbrev Label := Fin 22

def supportSets (x : Config) (n : ℕ) : Set (Finset Label) :=
  {s | s.card = n ∧ ∃ (v : V) (b : ℝ), v ≠ 0 ∧
    ∀ i, ⟪v, x i⟫ ≤ b ∧ (i ∈ s ↔ ⟪v, x i⟫ = b)}


/-- A simultaneous size and absolute approximation bound, in integer units. -/
structure Box (r e x : ℝ) (q : ℤ) : Prop where
  size : |x| ≤ r
  bound : |(q : ℝ)| ≤ r
  err : |x - (q : ℝ)| ≤ e

namespace Box

variable {r e s f x y : ℝ} {p q : ℤ}

theorem neg (h : Box r e x p) : Box r e (-x) (-p) :=
  ⟨by simpa using h.size, by simpa using h.bound, by rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]; exact h.err⟩

theorem add (h : Box r e x p) (k : Box s f y q) :
    Box (r+s) (e+f) (x+y) (p+q) :=
  ⟨(abs_add_le x y).trans (add_le_add h.size k.size),
   by simpa using (abs_add_le (p : ℝ) q).trans (add_le_add h.bound k.bound),
   calc
     |x + y - ↑(p+q)| = |(x - ↑p) + (y - ↑q)| := by rw [Int.cast_add, add_sub_add_comm]
     _ ≤ e + f := (abs_add_le _ _).trans (add_le_add h.err k.err)⟩

theorem mul (h : Box r e x p) (k : Box s f y q) :
    Box (r*s) (r*f + e*s) (x*y) (p*q) :=
  ⟨by simpa [abs_mul] using mul_le_mul h.size k.size (abs_nonneg _) ((abs_nonneg _).trans h.size),
   by simpa [abs_mul] using mul_le_mul h.bound k.bound (abs_nonneg _) ((abs_nonneg _).trans h.bound),
   calc
     |x * y - ↑(p*q)| = |x * (y - ↑q) + (x - ↑p) * ↑q| := by
       conv_rhs => rw [mul_sub, sub_mul, sub_add_sub_cancel]
       rw [Int.cast_mul]
     _ ≤ _ := (abs_add_le _ _).trans (add_le_add
       (by simpa [abs_mul] using mul_le_mul h.size k.err (abs_nonneg _) ((abs_nonneg _).trans h.size))
       (by simpa [abs_mul] using mul_le_mul h.err k.bound (abs_nonneg _) ((abs_nonneg _).trans h.err)))⟩

end Box

structure Grid where
  x : ℤ
  y : ℤ
  z : ℤ

def table : Label → Grid :=
  ![⟨10000, 0, 0⟩,
    ⟨-7002, 1398, 7002⟩,
    ⟨7002, -7002, 1398⟩,
    ⟨-10000, 0, 0⟩,
    ⟨-7002, -1398, -7002⟩,
    ⟨5774, -5774, -5774⟩,
    ⟨0, 10000, 0⟩,
    ⟨0, 0, -10000⟩,
    ⟨-5774, 5774, -5774⟩,
    ⟨1398, 7002, -7002⟩,
    ⟨1398, -7002, 7002⟩,
    ⟨0, -10000, 0⟩,
    ⟨7002, -1398, 7002⟩,
    ⟨5774, 5774, 5774⟩,
    ⟨-7002, 7002, 1398⟩,
    ⟨7002, 1398, -7002⟩,
    ⟨-7002, -7002, -1398⟩,
    ⟨0, 0, 10000⟩,
    ⟨-1398, -7002, -7002⟩,
    ⟨7002, 7002, -1398⟩,
    ⟨-5774, -5774, 5774⟩,
    ⟨-1398, 7002, 7002⟩]

structure Cell (x : V) (p : Grid) : Prop where
  fst : Box 10000 1 (10000 * x 0) p.x
  snd : Box 10000 1 (10000 * x 1) p.y
  thd : Box 10000 1 (10000 * x 2) p.z

theorem inner_xyz (x y : V) :
    ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem negCell {x : ℝ} {p : ℤ} (h : Box 10000 1 (10000 * x) p) :
    Box 10000 1 (10000 * -x) (-p) := by simpa only [mul_neg] using h.neg

theorem mkCell {x : ℝ} {p : ℤ} (hp : |(p : ℝ)| ≤ 9999)
    (lo : (p : ℝ) - 1 ≤ 10000 * x) (hi : 10000 * x ≤ (p : ℝ) + 1) :
    Box 10000 1 (10000 * x) p :=
  ⟨abs_le.mpr ⟨by linarith [(abs_le.mp hp).1], by linarith [(abs_le.mp hp).2]⟩,
    hp.trans (by norm_num), abs_le.mpr ⟨by linarith, by linarith⟩⟩

def approx (i j : Label) : ℤ :=
  (table i).x * (table j).x + (table i).y * (table j).y + (table i).z * (table j).z

theorem dot_bound {x : Config} (hc : ∀ i, Cell (x i) (table i)) (i j : Label) :
    |10^8 * ⟪x i,x j⟫ - (approx i j : ℝ)| ≤ 60000 :=
  have u := hc i
  have v := hc j
  have h := (((u.fst.mul v.fst).add (u.snd.mul v.snd)).add (u.thd.mul v.thd)).err
  by
    rw [inner_xyz, approx]
    convert h using 1 <;> ring_nf

def edge (i j : Label) : Bool := decide (i ≠ j ∧ 47500000 < approx i j)

set_option maxHeartbeats 3000000 in
theorem check_adj : ∀ i j : Label, i ≠ j →
    (edge i j = true → 57060000 < approx i j ∧ approx i j < 73940000) ∧
    (edge i j = false → approx i j < 29940000) := by decide +kernel

theorem pair_bounds {x : Config} (hc : ∀ i, Cell (x i) (table i))
    (i j : Label) (hne : i ≠ j) :
    (edge i j = true → 0.57 < ⟪x i,x j⟫ ∧ ⟪x i,x j⟫ < 0.74) ∧
    (edge i j = false → ⟪x i,x j⟫ < 0.30) :=
  have hg := (abs_le.mp (dot_bound hc i j))
  have hn := check_adj i j hne
  ⟨fun e =>
    have h1 : (57060000 : ℝ) < approx i j := by exact_mod_cast (hn.1 e).1
    have h2 : (approx i j : ℝ) < 73940000 := by exact_mod_cast (hn.1 e).2
    ⟨by linarith, by linarith⟩,
   fun e =>
    have h1 : (approx i j : ℝ) < 29940000 := by exact_mod_cast hn.2 e
    by linarith⟩

theorem right_bound {x : Config} (hc : ∀ i, Cell (x i) (table i))
    (i j : Label) (hne : i ≠ j) : ⟪x i,x j⟫ < 0.74 :=
  have h := pair_bounds hc i j hne
  (Bool.eq_false_or_eq_true (edge i j)).elim
    (fun t => (h.1 t).2)
    (fun t => (h.2 t).trans (by norm_num))

end T22.Face

