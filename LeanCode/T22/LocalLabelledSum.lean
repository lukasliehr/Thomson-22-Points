import CAP.Wsos.TypedSum
import T22.Stationary

/-! Sections 4 and 8. The same ordered sums treat labelled and repeated
classes, arbitrary directed multipliers and the special constant slot.
The factors 1/2 and 1/6 convert ordered into unordered contributions. -/
noncomputable section
namespace T22.Labelled
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

abbrev Label := Fin 22
abbrev Pair := Label → Label → ℝ
abbrev Triple := Label → Label → Label → ℝ

def off (p : Pair) : ℝ := ∑ i, ∑ j, if i ≠ j then p i j else 0
def trace (p : Pair) : ℝ := ∑ i, p i i

theorem off_add (p q : Pair) : off (fun i j => p i j + q i j) = off p + off q := by
  simp only [off, ← sum_add_distrib, ite_add_ite, add_zero]

theorem off_le {p q : Pair} (h : ∀ i j, i ≠ j → p i j ≤ q i j) :
    off p ≤ off q :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    if hij : i = j then by simp [hij] else by simpa only [if_pos hij] using h i j hij

theorem off_total (p : Pair) : off p + trace p = ∑ i, ∑ j, p i j :=
  have h : ∀ i j, (if i ≠ j then p i j else 0) + (if i = j then p i i else 0) = p i j :=
    fun i j => if hij : i = j then by simp [hij] else by simp [hij]
  by simpa only [off, trace, sum_add_distrib, sum_ite_eq, mem_univ, if_true] using
    sum_congr (s₁ := univ) rfl fun i _ => sum_congr (s₁ := univ) rfl fun j _ => h i j

theorem off_energy (Y : Config) :
    off (fun i j => ‖Y i - Y j‖⁻¹) = 2 * energy Y :=
  have h : trace (fun i j => ‖Y i - Y j‖⁻¹) = 0 := by simp [trace]
  calc
    _ = _ := (add_zero _).symm
    _ = _ := (congrArg (off (fun i j => ‖Y i - Y j‖⁻¹) + ·) h.symm)
    _ = _ := off_total _
    _ = _ := (twice_energy Y).symm

def diagonal (s : Triple) (i j : Label) : ℝ :=
  s i i j + s i j i + s i j j + s j j i + s j i j + s j i i

def allocated (s share : Triple) (i j : Label) : ℝ :=
  (∑ k, if i ≠ k ∧ j ≠ k then share i j k else 0) + diagonal s i j

def tri (s share : Triple) (i j k : Label) : ℝ :=
  share i j k + share i k j + share j k i - 2 * (s i j k + s j i k + s k i j)

def K (s share : Triple) (z extra : Pair) (i j : Label) :=
  allocated s share i j + 2 * z i j - extra i j

/-- Lower sum of charged triple constants, including all coincidence terms. -/
def lower (s c : Triple) (z loss : Pair) : ℝ :=
  dsum3 c / 6 - (∑ i, s i i i) - trace z - off loss / 2

theorem share_bound {s share c : Triple}
    (hs : ∀ i, 0 ≤ ∑ j, ∑ k, s i j k)
    (hc : ∀ i j k, Distinct3 i j k → c i j k ≤ tri s share i j k) :
    dsum3 c ≤ 3 * off (allocated s share) + 6 * ∑ i, s i i i :=
  typed_sum s share c (allocated s share) hs
    (fun _ _ _ => (add_sub_cancel_right _ _).symm) hc

/-- Energy comparison for directed data. No symmetry of the multipliers,
the extras, the shares or the root coefficients is needed. -/
theorem compare {Y : Config} {s share c : Triple} {z extra loss : Pair}
    (hs : ∀ i, 0 ≤ ∑ j, ∑ k, s i j k)
    (hz : 0 ≤ ∑ i, ∑ j, z i j)
    (hc : ∀ i j k, Distinct3 i j k → c i j k ≤ tri s share i j k)
    (hk : ∀ i j, i ≠ j → K s share z extra i j ≤ ‖Y i - Y j‖⁻¹ + loss i j) :
    lower s c z loss ≤ energy Y + off extra / 2 :=
  have h₁ := share_bound hs hc
  have h₂ : 0 ≤ off z + trace z := hz.trans_eq (off_total z).symm
  have hp : ∀ i j, i ≠ j → allocated s share i j + (z i j + z i j)
      ≤ ‖Y i - Y j‖⁻¹ + loss i j + extra i j :=
    fun i j hij => by simpa only [K, two_mul] using sub_le_iff_le_add.mp (hk i j hij)
  have h₃ : off (allocated s share) + (off z + off z) ≤ 2 * energy Y + off loss + off extra :=
    calc
      _ = off (fun i j => allocated s share i j + (z i j + z i j)) := by rw [off_add, off_add]
      _ ≤ off (fun i j => ‖Y i - Y j‖⁻¹ + loss i j + extra i j) := off_le hp
      _ = _ := by rw [off_add, off_add, off_energy]
  by unfold lower; linarith only [h₁, h₂, h₃]

theorem off_zero : off (fun _ _ => 0) = 0 := by simp [off]

end T22.Labelled
