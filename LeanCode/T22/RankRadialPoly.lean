import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import CAP.UniPos.PolySound
import CAP.Enum.ListSound

/-!
# Integer polynomial operations for the radial comparisons
The coefficients are stored in increasing order and evaluated by Horner's
rule. Each sign certificate matches every coefficient in the kernel.
-/
noncomputable section
namespace T22.Rank.Radial
open  CAP.UniPos CAP.Enum Finset

abbrev Coeff := List ℤ
def eval (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::l => a + x * eval x l

def plus : Coeff → Coeff → Coeff
  | [], b => b
  | a, [] => a
  | a::s, b::t => (a+b) :: plus s t

def scale (a : ℤ) (l : Coeff) : Coeff := l.map (a * ·)
def stretch : Coeff → Coeff
  | [] => []
  | a::s => a::0::stretch s

theorem plus_eq (r : ℝ) (p q : Coeff) :
    eval r (plus p q) = eval r p + eval r q := by
  induction p generalizing q with
  | nil => simp [eval, plus]
  | cons a p ih =>
    cases q with
    | nil => simp [eval, plus]
    | cons b q =>
      simp only [plus, eval, ih, Int.cast_add]
      ring

theorem scale_eq (r : ℝ) (a : ℤ) (p : Coeff) :
    eval r (scale a p) = a * eval r p := by
  induction p with
  | nil => simp [eval,scale]
  | cons b p ih =>
    simp only [scale, List.map_cons, eval, Int.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem stretch_eq (r : ℝ) (p : Coeff) :
    eval r (stretch p) = eval (r^2) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [stretch, eval, eval, eval, ih]
    simp [sq,mul_assoc]

theorem power_sum (r : ℝ) (p : Coeff) :
    eval r p = ∑ i ∈ range (p.length+1), ((p.getD i 0 : ℤ) : ℝ) * r^i := by
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    rw [eval, ih, List.length_cons, Finset.sum_range_succ' _ (p.length+1)]
    simp [List.getD, mul_sum, pow_succ', mul_left_comm, add_comm]

structure Sign where
  data : ℕ
  cuts : List ℕ

def params (p : Coeff) : PParams := ⟨p.length, 704, 704, 4096, 48, 0, 0⟩

def accepts (l u : ℕ) (p : Coeff) (h : Sign) : Bool :=
  (lastCut l h.cuts == u) &&
    (allBelow (fun k => coefZG (params p) h.data k == p.getD k 0) (p.length+1) &&
    checkPoly (params p) h.data l h.cuts)

theorem accepts_sound {l u : ℕ} {p : Coeff} {t : Sign}
    (h : accepts l u p t = true) {r : ℝ} (hl : l / 2^48 ≤ r) (hu : r ≤ u / 2^48) :
    0 ≤ eval r p :=
  let ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp h
  let ⟨he,hp⟩ := Bool.and_eq_true_iff.mp hc
  have e : pEvalG (params p) t.data r = eval r p := by
    rw [power_sum]
    exact sum_congr rfl fun i hi => by rw [eq_of_beq ((allBelow_iff _ _).mp he i (mem_range.mp hi))]
  have hh := checkPoly_sound (params p) t.data l t.cuts hp r
    (by simpa [params] using hl)
    (by simpa [params, eq_of_beq hv] using hu)
  hh.1.trans_eq e

end T22.Rank.Radial

