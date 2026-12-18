import T22.FaceMarkedMode

/-! Scalar multipliers for the restrictions in each qx rule. The proof
reads the original edge list, so it applies to a marked case without
requiring the marking to have any graph symmetry. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

open Rank.Labels Moment.Marked Endgame
namespace Piece

structure Rates where
  first : ℕ
  last : ℕ
  atVertex : ℕ
  forced : ℕ
  demand : ℕ

namespace Rates
variable {Y : Config} {q w : ℕ} {m : Mesh} {c : Condition}

def legal (q : ℕ) (m : Mesh) (x : ℕ) :=
  x < m.edges.length ∧ (m.atEdge x).1 < (m.atEdge x).2 ∧ edge q (m.atEdge x).1 (m.atEdge x).2 = true

def applies (q : ℕ) (m : Mesh) (xs : List ℕ) (z : ℕ) :=
  z = 0 ∨ ∀ x ∈ xs, legal q m x

def valid (r : Rates) (q : ℕ) (m : Mesh) (c : Condition) :=
  applies q m c.inserted r.forced ∧ applies q m c.group r.demand

instance (r : Rates) (q : ℕ) (m : Mesh) (c : Condition) : Decidable (r.valid q m c) := by
  unfold valid applies legal
  infer_instance

def amount (m : Mesh) (xs : List ℕ) (i j : Label) :=
  xs.countP fun x => m.atEdge x == (i,j)

def charge (Y : Config) (q : ℕ) (m : Mesh) (xs : List ℕ) (i j : Label) : ℝ :=
  if j ∈ Price.actual Y q i then amount m xs i j else 0

theorem count (Y : Config) {xs : List ℕ} (h : ∀ x ∈ xs, legal q m x) :
    Rank.pairs (charge Y q m xs) =
      (xs.countP fun x => (marking m Y).getD x false : ℕ) := by
  induction xs with
  | nil => simp [Rank.pairs,charge,amount]
  | cons x xs ih =>
    let a := (m.atEdge x).1
    let b := (m.atEdge x).2
    have e := h x (by simp)
    have ab : a < b := e.2.1
    have wb : b ∈ Price.actual Y q a ↔ (marking m Y).getD x false = true := by
      rw [marking_edge Y e.1,Price.inserted,and_iff_right e.2.2];rfl
    have inc (i j : Label) : (if i < j then charge Y q m (x::xs) i j else 0) =
        (if i < j then charge Y q m xs i j else 0) +
        (if i = a then if j = b then (if (marking m Y).getD x false then 1 else 0) else 0 else 0) := by
      have ix : (m.atEdge x == (i,j)) = true ↔ i = a ∧ j = b := by
        rw [beq_iff_eq,← Prod.eta (m.atEdge x),Prod.mk.injEq]
        exact and_congr eq_comm eq_comm
      unfold charge amount
      rw [List.countP_cons]
      by_cases ia : i = a
      · subst i
        by_cases jb : j = b
        · subst j;simp [ix,ab,wb];split <;> simp_all
        · simp [ix,jb]
      · simp [ix,ia]
    have step := ih (fun y hy => h y (by simp [hy]))
    unfold Rank.pairs at step ⊢
    simp only [inc,sum_add_distrib,step,← ite_sum_zero,sum_ite_eq',mem_univ,
      if_true,List.countP_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem shadow (Y : Config) (q : ℕ) (m : Mesh) (xs : List ℕ) (z : ℕ)
    (h : applies q m xs z) {n : ℕ}
    (lo : n ≤ xs.countP (fun x => (marking m Y).getD x false)) :
    (z:ℝ) * n ≤ Rank.pairs (fun i j => z * charge Y q m xs i j) := by
  rw [show Rank.pairs (fun i j => z * charge Y q m xs i j) = (z:ℝ)*Rank.pairs (charge Y q m xs)
    by simp only [Rank.pairs,mul_sum,mul_ite,mul_zero]]
  rcases h with h|h
  · simp [h]
  rw [count Y h]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lo) (Nat.cast_nonneg _)

end Rates
end Piece
end T22.Labelled.Seal.Marked
