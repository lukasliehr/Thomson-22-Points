import T22.LocalLabelledResidual
import T22.LocalLabelledRoot

/-! Reduction to the cube and to the chord segment, with closed endpoints.
The residual on a chord segment produces a loss divided by its *lower*
endpoint, which is strictly positive by the witness. -/
noncomputable section
namespace T22.Labelled
open MvPolynomial
open scoped RealInnerProductSpace

structure Span where
  lo : ℝ
  hi : ℝ
  ordered : lo < hi

def Span.coord (s : Span) (t : ℝ) : ℝ := (2*t-s.lo-s.hi)/(s.hi-s.lo)
def Span.affine (s : Span) (a : Fin 3) : Poly :=
  C ((s.lo+s.hi)/2) + C ((s.hi-s.lo)/2) * X a

theorem Span.cube (s : Span) {t : ℝ} (ht : t ∈ Set.Icc s.lo s.hi) :
    |s.coord t| ≤ 1 :=
  have h := sub_pos.mpr s.ordered
  abs_le.mpr ⟨(le_div_iff₀ h).mpr (by linarith only [ht.1]),
    (div_le_iff₀ h).mpr (by linarith only [ht.2])⟩

theorem Span.eval_affine (s : Span) {t : ℝ} {x : Vector3} {a : Fin 3}
    (hx : x a = s.coord t) : eval x (s.affine a) = t :=
  have h := sub_pos.mpr s.ordered
  have ht : (s.hi - s.lo) * s.coord t = 2*t - s.lo - s.hi := mul_div_cancel₀ _ h.ne'
  calc
    _ = (s.lo+s.hi)/2 + (s.hi-s.lo)/2 * s.coord t :=
      by simp only [affine,map_add,map_mul,eval_C,eval_X,hx]
    _ = t := by linarith only [ht]

def InBox (I : Label → Label → Span) (Y : Config) : Prop :=
  ∀ i j, i ≠ j → ⟪Y i,Y j⟫ ∈ Set.Icc (I i j).lo (I i j).hi

structure Chord (I : Span) extends Span where
  positive : 0 < lo
  low_sq : lo^2 ≤ 2 - 2 * I.hi
  high_sq : 2 - 2 * I.lo ≤ hi^2

theorem chord_sq {Y : Config} (hy : admissible Y) (i j : Label) :
    ‖Y i - Y j‖^2 = 2 - 2*⟪Y i,Y j⟫ := by
  simp [norm_sub_sq_real,hy.2]; ring

theorem Chord.mem {I : Span} (s : Chord I) {Y : Config} (hy : admissible Y)
    {i j : Label} (ht : ⟪Y i,Y j⟫ ∈ Set.Icc I.lo I.hi) :
    ‖Y i - Y j‖ ∈ Set.Icc s.lo s.hi :=
  have hd := chord_sq hy i j
  have h₀ := norm_nonneg (Y i - Y j)
  have h₁ := s.positive.trans s.ordered
  ⟨(sq_le_sq₀ s.positive.le h₀).mp (by linarith only [hd, ht.2, s.low_sq]),
    (sq_le_sq₀ h₀ h₁.le).mp (by linarith only [hd, ht.1, s.high_sq])⟩

def loss (d s₀ : ℝ) : ℝ := max 0 (-d) / s₀

theorem of_minorant {r s₀ d k : ℝ} (hs : 0 < s₀) (hr : s₀ ≤ r)
    (hd : d ≤ 1 - r*k) : k ≤ r⁻¹ + loss d s₀ :=
  have hp := hs.trans_le hr
  have he : 0 ≤ loss d s₀ := div_nonneg (le_max_left _ _) hs.le
  have he' : -d ≤ r * loss d s₀ :=
    calc
      _ ≤ max 0 (-d) := le_max_right _ _
      _ = s₀ * loss d s₀ := (mul_div_cancel₀ _ hs.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hr he
  (mul_le_mul_iff_right₀ hp).mp (by rw [mul_add,mul_inv_cancel₀ hp.ne']; linarith only [hd,he'])

end T22.Labelled
