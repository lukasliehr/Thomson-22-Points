import T22.LocalLabelledSum
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import T22.RankFeatures
import T22.Stationary

/-! Section 8.1. Rotating a root to the north pole gives the positivity of
the angular kernel at any root. An extra row at the root represents the
constant slot, so its diagonal is counted exactly once. -/
noncomputable section
namespace T22.Labelled
open Finset Matrix Rank.Zonal
open scoped RealInnerProductSpace

theorem north {p : V} (hp : ‖p‖ = 1) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ x : V, R x 2 = ⟪p,x⟫ :=
  let z : V := EuclideanSpace.single 2 1
  have hz : ‖p‖ = ‖z‖ := by simp [hp,z]
  let R := (Submodule.span ℝ ({p-z} : Set V))ᗮ.reflection
  have h : R p = z := Submodule.reflection_sub hz
  ⟨R, fun x => calc
    _ = ⟪z,R x⟫ := by simp [z,EuclideanSpace.inner_single_left]
    _ = ⟪p,x⟫ := by rw [← h, R.inner_map_map]⟩

theorem gram_nonneg {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ 1 + 2*⟪x,y⟫*⟪x,z⟫*⟪y,z⟫ - ⟪x,y⟫^2 - ⟪x,z⟫^2 - ⟪y,z⟫^2 :=
  let ⟨R,hR⟩ := north hx
  by simpa only [hR, R.inner_map_map] using
    det_nonneg ((R.norm_map y).trans hy) ((R.norm_map z).trans hz)

/-- Arbitrary real PSD coefficients, including repeated endpoint classes. -/
theorem at_root {Y : Config} (hy : admissible Y) (i : Label)
    {A : Matrix Label Label ℝ} (ha : A.PosSemidef) (k : ℕ) :
    0 ≤ ∑ j, ∑ h, A j h * Q k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ :=
  let ⟨R,hR⟩ := north (hy.2 i)
  have hu : ∀ j, ‖R (Y j)‖ = 1 := fun j => (R.norm_map (Y j)).trans (hy.2 j)
  by simpa only [mul_one, hR, R.inner_map_map] using Q_nonneg ha hu k (fun _ => 1)

/-- A dyadic matrix supplied by columns represents exactly this real Gram form. -/
def gram {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (e : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  let A : Matrix (Fin m) (Fin n) ℝ := fun i j => (M i j : ℝ) / 2^e
  A * A.conjTranspose

theorem gram_psd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (e : ℕ) :
    (gram M e).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

theorem gram_entry {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (e : ℕ) (i j : Fin m) :
    gram M e i j = (∑ c, (M i c : ℝ) * M j c) / 4^e :=
  have h : (4:ℝ)^e = 2^e * 2^e := by rw [← mul_pow]; norm_num
  let A : Matrix (Fin m) (Fin n) ℝ := fun i j => (M i j : ℝ) / 2^e
  calc
    _ = ∑ c, A i c * A.conjTranspose c j := Matrix.mul_apply
    _ = _ := by simp only [Matrix.conjTranspose_apply,star_trivial,h,sum_div]; simp [A,div_mul_div_comm]

/-- Each row consists of all feature values at one endpoint. In particular,
the order-zero row at the root itself can store the vector rho. -/
structure Angular where
  n : ℕ
  F : Matrix (Fin n) (Fin n) ℝ
  positive : F.PosSemidef
  feature : Label → Fin n → Polynomial ℝ

def Angular.phi (A : Angular) (j : Label) (x : ℝ) (a : Fin A.n) : ℝ :=
  (A.feature j a).eval x

def Angular.table (A : Angular) (Y : Config) (i : Label) :
    Matrix Label (Fin A.n) ℝ := fun j => A.phi j ⟪Y i,Y j⟫

def Angular.value (A : Angular) (Y : Config) (i : Label) (k : ℕ) (j h : Label) : ℝ :=
  (A.table Y i * A.F * (A.table Y i).conjTranspose) j h *
    Q k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫

theorem Angular.nonneg (A : Angular) {Y : Config} (hy : admissible Y)
    (i : Label) (k : ℕ) : 0 ≤ ∑ j, ∑ h, A.value Y i k j h :=
  at_root hy i (A.positive.mul_mul_conjTranspose_same _) k

theorem Angular.expand (A : Angular) (Y : Config) (i : Label) (k : ℕ) (j h : Label) :
    A.value Y i k j h =
      (∑ b, ∑ a, A.phi j ⟪Y i,Y j⟫ a * A.F a b * A.phi h ⟪Y i,Y h⟫ b) *
        Q k ⟪Y i,Y j⟫ ⟪Y i,Y h⟫ ⟪Y j,Y h⟫ := by
  simp [Angular.value, Angular.table, Matrix.mul_apply, sum_mul]

theorem Angular.diag (A : Angular) {Y : Config} (hy : admissible Y) (i : Label)
    (k : ℕ) (j : Label) :
    A.value Y i k j j =
      (∑ b, ∑ a, A.phi j ⟪Y i,Y j⟫ a * A.F a b * A.phi j ⟪Y i,Y j⟫ b) *
        (1 - ⟪Y i,Y j⟫^2)^k := by
  simp [A.expand, hy.2, Q_diag]

end T22.Labelled
