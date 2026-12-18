import T22.LocalBoostKernel
import T22.LocalPair

/-! # Two quadratic forms in the order of the showcase -/
namespace T22.Boost
open scoped RealInnerProductSpace
noncomputable section

abbrev Label := Fin 22
abbrev EVec := Fin 66 → ℝ
abbrev EMat := Matrix (Fin 66) (Fin 66) ℝ
def unstack : Fin 66 ≃ Label × Fin 3 := (@finProdFinEquiv 22 3).symm
def idx (i : Label) (k : Fin 3) : Fin 66 := unstack.symm (i,k)
def M : EMat := Matrix.of fun r c => (((invEntry r c).1:ℝ) - bias) / 2^48
def localPiece (i j : Label) (x y : V) : ℝ :=
  ∑ k, ∑ l, x k * (M (idx i k) (idx j l) * y l)
def leverage (X : Config) (i j : Label) : ℝ :=
  (localPiece i i (X j) (X j) + localPiece i j (X j) (X i)) +
  (localPiece j i (X i) (X j) + localPiece j j (X i) (X i))
def h (s : ℝ) : ℝ :=
  21/1000 * Real.sqrt (2*(1-s^2) + ((10000:ℝ)⁻¹)^2) + (1+|s|)*(21/1000)^2/2
def envelope (b : Bool) (X : Config) (i j : Label) : ℝ :=
  if b then Real.sqrt (3/20 * (21/1000)^2 * leverage X i j) + (21/1000)^2/2
  else h ⟪X i,X j⟫
def chordTop (b : Bool) (X : Config) (i j : Label) : ℝ :=
  Real.sqrt (‖X i-X j‖^2 + 2 * envelope b X i j)
def c (u v : ℝ) := 2 * (2*u+v)/(u^3*v*(u+v)^2)
def coeff (u v : ℝ) := 180*c u v / (180 + c u v)
def beta (b : Bool) (X : Config) (i j : Label) : ℝ := coeff ‖X i-X j‖ (chordTop b X i j)

theorem beta_swap (b : Bool) (X : Config) (i j : Label) : beta b X j i = beta b X i j :=
  have he : leverage X j i = leverage X i j := by unfold leverage; ring
  by simp only [beta, chordTop, envelope, he, norm_sub_rev (X j) (X i), real_inner_comm (X i) (X j)]

def half (X : Config) (i j : Label) : ℝ := (2 * ‖X i-X j‖ ^ 3)⁻¹
def rotation (X : Config) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) : ℝ :=
  (if k = l then ⟪X i,X j⟫ else 0) - X i l * X j k
def radialPair (b : Bool) (X : Config) (i : Label) (k l : Fin 3) (t : Label) : ℝ :=
  if i = t then 0 else beta b X i t * X t k * X t l -
    (if k = l then ⟪X i,X t⟫ * half X i t else 0)
def interaction (b : Bool) (X : Config) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) : ℝ :=
  if i = j then 360 * X i k * X i l + ∑ t, radialPair b X i k l t
  else beta b X i j * X j k * X i l + (if k = l then half X i j else 0)
def entry (b : Bool) (X : Config) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) : ℝ :=
  rotation X i k j l + interaction b X i k j l
def H (b : Bool) (X : Config) : Matrix (Fin 66) (Fin 66) ℝ :=
  fun r c => entry b X (unstack r).1 (unstack r).2 (unstack c).1 (unstack c).2

end
end T22.Boost


