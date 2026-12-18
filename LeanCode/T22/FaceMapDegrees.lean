import T22.FaceMapEuler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! C07. Padded pole tests and the degree-defect identity. -/

open scoped RealInnerProductSpace
noncomputable section
namespace T22.DrawingCounts
open Finset

def neighbors (Y : Config) (i : Fin 22) : Finset (Fin 22) :=
  (univ.erase i).filter fun j => 0.475 ≤ ⟪Y i,Y j⟫

def degree (Y : Config) (i : Fin 22) := (neighbors Y i).card

theorem mem_neighbors {Y : Config} {i j : Fin 22} :
    j ∈ neighbors Y i ↔ j ≠ i ∧ 0.475 ≤ ⟪Y i,Y j⟫ := by
  simp [neighbors]

open T22.Drawing

structure PoleTests (Y : Config) : Prop where
  low : ∀ i (A : Finset (Fin 22)), i ∉ A → A.card = 3 →
    (∀ j, j ≠ i → j ∉ A → ⟪Y i,Y j⟫ ≤ 0.48) → 185.287780 < energy Y
  high : ∀ i (A : Finset (Fin 22)), i ∉ A → A.card = 8 →
    (∀ j ∈ A, 0.45 ≤ ⟪Y i,Y j⟫) → 185.310453 < energy Y

theorem degree_lower {Y : Config} (ht : PoleTests Y) (hu : energy Y ≤ 185.28753615)
    (i : Fin 22) : 4 ≤ degree Y i :=
  le_of_not_gt fun h =>
    have hlo : (neighbors Y i).card ≤ 3 := Nat.le_of_lt_succ h
    have hsub : neighbors Y i ⊆ univ.erase i := filter_subset _ _
    have hsize : 3 ≤ (univ.erase i).card := by simp
    let ⟨A, ha, hb, hn⟩ := exists_subsuperset_card_eq hsub hlo hsize
    have hp := ht.low i A (fun e => notMem_erase i univ (hb e)) hn fun j hj hjA =>
      le_trans (le_of_not_ge (fun hv => hjA (ha (mem_neighbors.mpr ⟨hj, hv⟩)))) (by norm_num)
    by linarith only [hp, show energy Y ≤ 185.28753615 from hu]

theorem degree_upper {Y : Config} (ht : PoleTests Y) (hu : energy Y ≤ 185.28753615)
    (i : Fin 22) : degree Y i ≤ 7 :=
  le_of_not_gt fun h =>
    have hhi : 8 ≤ (neighbors Y i).card := h
    let ⟨A, _, hb, hn⟩ := exists_subsuperset_card_eq (empty_subset (neighbors Y i))
      (by simp) hhi
    have hp := ht.high i A (fun e => (mem_neighbors.mp (hb e)).1 rfl) hn
      (fun _ hj => le_trans (by norm_num) (mem_neighbors.mp (hb hj)).2)
    by linarith only [hp, show energy Y ≤ 185.28753615 from hu]

def sumDeg (Y : Config) : ℕ := ∑ i, degree Y i
def nDeg (Y : Config) (k : ℕ) := (univ.filter fun i => degree Y i = k).card
def wedges (Y : Config) := ∑ i, (degree Y i).choose 2

theorem pointwise {d : ℕ} (hl : 4 ≤ d) (hu : d ≤ 7) :
    d.choose 2 + 15 = 5*d + (if d = 4 then 1 else 0) + (if d = 7 then 1 else 0) := by
  interval_cases d <;> decide

structure Degrees (Y : Config) : Prop where
  lower : ∀ i, 4 ≤ degree Y i
  upper : ∀ i, degree Y i ≤ 7

theorem valid_degrees {Y : Config} (ht : PoleTests Y) (hu : energy Y ≤ 185.28753615) : Degrees Y :=
  ⟨degree_lower ht hu, degree_upper ht hu⟩

theorem degree_counts {Y : Config} (hd : Degrees Y) :
    wedges Y + 330 = 5 * sumDeg Y + nDeg Y 4 + nDeg Y 7 :=
  by simpa [wedges, nDeg, sumDeg, sum_add_distrib, ← mul_sum]
     using sum_congr (s₁ := univ) rfl (fun i _ => pointwise (hd.lower i) (hd.upper i))

/-- Euler's formula, written with c−1 extra components and the sum of
    excess lengths of nontriangular faces. -/
structure DrawingStats (Y : Config) where
  edges : ℕ
  triangles : ℕ
  extraComponents : ℕ
  excess : ℕ
  twice : sumDeg Y = 2 * edges
  incidence : 3 * triangles ≤ 2 * edges
  euler : triangles + 80 = 2 * edges + 8 * extraComponents + excess


def common (Y : Config) (i j : Label) := (neighbors Y i ∩ neighbors Y j).card

def EdgeCommon (Y : Config) : Prop :=
  ∀ i j, j ∈ neighbors Y i → common Y i j ≤ 2

def H {Y : Config} (s : DrawingStats Y) : ℤ :=
  (s.triangles : ℤ) - 2 * s.edges + 80

def defect {Y : Config} (s : DrawingStats Y) : ℤ :=
  (wedges Y : ℤ) - 10 * s.edges + 330

structure Reduced {Y : Config} (s : DrawingStats Y) : Prop where
  connected : s.extraComponents = 0
  triQuad : s.excess = 0
  minEdges : 54 ≤ s.edges
  maxEdges : s.edges ≤ 60
  maxDefect : nDeg Y 4 + nDeg Y 7 ≤ 5
  nearFull : 59 ≤ s.edges → nDeg Y 4 + nDeg Y 7 ≤ 4

end T22.DrawingCounts
