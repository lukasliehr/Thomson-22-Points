import T22.RankEnergy
import T22.RankLabels

/-!
# Section 5, recounting the shares of a pair

A third label contributes one of three values depending on the number
of other contacts. The incidence expansion below derives the coefficients
of the three values from the graph bits. This includes the subtraction
of the two forbidden third labels.
-/

noncomputable section
namespace T22.Rank
open Finset Labels

def degree (q : ℕ) (i : Label) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun j n => Nat.add n (edge q i (vertex j)).toNat) 22

def common (q : ℕ) (i j : Label) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k n => Nat.add n (edge q i (vertex k) && edge q j (vertex k)).toNat) 22

theorem edge_swap (q : ℕ) (i j : Label) : edge q i j = edge q j i := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · simp [edge, Nat.blt_eq, h, h.asymm]
  · simp [edge, h]
  · simp [edge, Nat.blt_eq, h, h.asymm]

theorem edge_diag (q : ℕ) (i : Label) : edge q i i = false := by simp [edge]

private theorem fold_sum (f : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i s => Nat.add s (f i)) n =
      ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + f n) ih

theorem degree_eq (q : ℕ) (i : Label) : degree q i = ∑ k, (edge q i k).toNat := by
  simpa [vertex, Nat.mod_eq_of_lt (Fin.isLt _)] using!
    fold_sum (fun k => (edge q i (vertex k)).toNat) 22

theorem common_eq (q : ℕ) (i j : Label) :
    common q i j = ∑ k, (edge q i k && edge q j k).toNat := by
  simpa [vertex, Nat.mod_eq_of_lt (Fin.isLt _)] using!
    fold_sum (fun k => (edge q i (vertex k) && edge q j (vertex k)).toNat) 22

theorem incidence_term (a b : Bool) (f : ℕ → ℝ) :
    f (a.toNat + b.toNat) = f 0 + ((a.toNat : ℝ) + b.toNat) * (f 1 - f 0) +
       ((a && b).toNat : ℝ) * (f 2 - 2*f 1 + f 0) := by
  cases a <;> cases b <;> norm_num
  ring

theorem incidence (q : ℕ) {i j : Label} (hne : i ≠ j) (f : ℕ → ℝ) :
    let e := ((edge q i j).toNat : ℝ)
    let d := ((degree q i + degree q j : ℕ) : ℝ)
    let c := (common q i j : ℝ)
    (∑ k, if i ≠ k ∧ j ≠ k then f ((edge q i k).toNat + (edge q j k).toNat) else 0) =
      (20 - d + 2*e + c)*f 0 + (d - 2*e - 2*c)*f 1 + c*f 2 :=
  let z := f (edge q i j).toNat
  have hz : z = f 0 + (edge q i j).toNat * (f 1 - f 0) := by
    unfold z
    cases edge q i j <;> simp
  have point (k : Label) :
      (if i ≠ k ∧ j ≠ k then f ((edge q i k).toNat + (edge q j k).toNat) else 0) =
      f ((edge q i k).toNat + (edge q j k).toNat) - (if i = k then z else 0) -
        (if j = k then z else 0) :=
    if hi : i = k then by simp [← hi, hne.symm, edge_diag, edge_swap q j i, z]
    else if hj : j = k then by simp [← hj, hne, edge_diag, z] else by simp [hi,hj]
  by
    simp only [point]
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, if_true, incidence_term,
      sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, hz,
      degree_eq, common_eq, Nat.cast_add, Nat.cast_sum, show Fintype.card Label = 22 by decide]
    ring

structure ValidCounts (q : ℕ) : Prop where
  deg : ∀ i, 4 ≤ degree q i ∧ degree q i ≤ 10
  adj : ∀ i j, i < j → edge q i j = true → common q i j = 2

theorem common_le (q : ℕ) (i j : Label) : common q i j ≤ degree q i := by
  rw [degree_eq, common_eq]
  exact sum_le_sum fun k _ => by cases edge q i k <;> cases edge q j k <;> decide

theorem common_plus (q : ℕ) (i j : Label) :
    common q i j + (edge q i j).toNat ≤ degree q i :=
  have ht (k : Label) :
      (edge q i k && edge q j k).toNat + (if j = k then (edge q i j).toNat else 0)
        ≤ (edge q i k).toNat :=
    if h : j = k then by simp [← h, edge_diag]
    else by simp [h]; cases edge q i k <;> cases edge q j k <;> decide
  by simpa [common_eq, degree_eq, sum_add_distrib] using! sum_le_sum (s := univ) (fun i _ => ht i)

theorem common_swap (q : ℕ) (i j : Label) : common q i j = common q j i := by
  simp only [common_eq, Bool.and_comm (edge q i _) (edge q j _)]


variable {q : ℕ} {i j : Label}


def key (e i j c : ℕ) : ℕ := 1024*e+128*i+16*j+c

def pairType (q : ℕ) (i j : Label) : ℕ :=
  key (edge q i j).toNat (min (degree q i) (degree q j) - 4)
     (max (degree q i) (degree q j) - 4) (common q i j)

def neighbors (q : ℕ) (i : Label) : Finset Label := univ.filter fun j => edge q i j

theorem common_card (q : ℕ) (i j : Label) :
    (neighbors q i ∩ neighbors q j).card = common q i j :=
  calc
    _ = ∑ k : Label, if k ∈ neighbors q i ∩ neighbors q j then 1 else (0 : ℕ) := by
      rw [sum_boole, Nat.cast_id]; exact congrArg card (by ext k; simp)
    _ = _ := by
      rw [common_eq]
      exact sum_congr rfl fun k _ => by
        simp only [neighbors, mem_inter, mem_filter, mem_univ, true_and]
        cases edge q i k <;> cases edge q j k <;> decide

end T22.Rank
