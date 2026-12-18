import T22.RankRoots
import T22.MomentCheb

/-! Pointwise positivity of all matrix kernels in the four-label
comparison, including both additional projection matrices used in
the two-insertion case. No symmetry of the configuration is required. -/
noncomputable section
namespace T22.Moment
open Matrix Finset Rank.Zonal
open scoped RealInnerProductSpace

variable {α β : Type} [Fintype α] [Fintype β]

def Positive (K : α → α → ℝ) : Prop :=
  ∀ w : α → ℝ, 0 ≤ ∑ i, ∑ j, w i * w j * K i j

theorem positive_position (X : α → V) : Positive (fun i j => ⟪X i,X j⟫) :=
  fun w =>
    have h := (real_inner_self_nonneg (x := ∑ i, w i • X i))
    by
      rw [sum_inner] at h
      simpa only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm] using h

theorem positive_scalar (s : α → ℝ) : Positive (fun i j => s i * s j) :=
  fun w =>
    (sq_nonneg (∑ i, w i * s i)).trans_eq (by
      simp only [sq,sum_mul_sum,mul_comm,mul_left_comm])

theorem positive_sum {K : β → α → α → ℝ} (h : ∀ k, Positive (K k)) :
    Positive (fun i j => ∑ k, K k i j) :=
  fun w =>
    have e := sum_nonneg (s := univ) (fun k _ => h k w)
    by
      simp only [mul_sum]
      exact e.trans_eq (sum_comm.trans (sum_congr rfl fun i _ => sum_comm))

theorem positive_scale {K : α → α → ℝ} (h : Positive K) (s : α → ℝ) :
    Positive (fun i j => s i * s j * K i j) :=
  fun w => (h (fun i => w i * s i)).trans_eq (by simp only [mul_left_comm,mul_comm])

theorem positive_zonal (X : α → V) (hx : ∀ i, ‖X i‖ = 1) (n : ℕ) :
    Positive (fun i j => Rank.Zonal.P n ⟪X i, X j⟫) :=
  fun w =>
    let A : Matrix (Fin 1) α ℝ := Matrix.of (fun _ i => w i)
    by simpa only [A,Matrix.mul_apply,conjTranspose_apply,of_apply,star_trivial,
      Fin.sum_univ_one] using projection (posSemidef_conjTranspose_mul_self A) hx n

theorem positive_root {Y : Config} (hy : admissible Y) (i : Vertex) (m : ℕ)
    (p : α → Vertex) :
    Positive (fun j k => Q m ⟪Y i,Y (p j)⟫ ⟪Y i,Y (p k)⟫ ⟪Y (p j),Y (p k)⟫) :=
  let ⟨w, hw⟩ := Rank.TripleSum.Q_frame hy i
  fun v =>
    have a := positive_scalar (fun j => (w (p j)^m).re) v
    have b := positive_scalar (fun j => (w (p j)^m).im) v
    (add_nonneg a b).trans_eq
      (by simpa only [← sum_add_distrib,← mul_add, Rank.TripleSum.gram] using
        (sum_congr (s₁ := univ) rfl fun j _ =>
          sum_congr (s₁ := univ) rfl fun k _ =>
            congrArg (v j*v k * ·) (hw m (p j) (p k)).symm))

def orthogonal (x y : V) : V := y - ⟪x,y⟫ • x

theorem projected {x : V} (hx : ‖x‖ = 1) (y z : V) :
    ⟪orthogonal x y,orthogonal x z⟫ = ⟪y,z⟫ - ⟪x,y⟫ * ⟪x,z⟫ := by
  simp only [orthogonal,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hx,real_inner_comm y x, one_pow, mul_one,sub_self,sub_zero]

theorem positive_projection {x : V} (hx : ‖x‖ = 1) (X : α → V) :
    Positive (fun i j => ⟪X i,X j⟫ - ⟪x,X i⟫ * ⟪x,X j⟫) :=
  fun w => (positive_position (fun i => orthogonal x (X i)) w).trans_eq
    (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (w i * w j * ·) (projected hx (X i) (X j)))

abbrev Quad := Fin 4 → V

def gram4 (X : Quad) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ⟪X i,X j⟫

theorem rank_identity (X : Quad) : (gram4 X).det = 0 :=
  let A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i k => X i k
  have e : gram4 X = A * Aᵀ := Matrix.ext fun i j =>
    by simp [gram4,A,mul_apply,PiLp.inner_apply,mul_comm]
  have h : (gram4 X).rank ≤ Fintype.card (Fin 3) :=
    e.symm ▸ (rank_mul_le_left A Aᵀ).trans (rank_le_card_width A)
  Classical.byContradiction fun h0 =>
    (by decide : ¬ Fintype.card (Fin 4) ≤ Fintype.card (Fin 3))
      ((rank_of_det_ne_zero h0).symm.trans_le h)

def exterior (a b : V) : V :=
  !₂[a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

theorem exterior_dot (a b c d : V) :
    ⟪exterior a b,exterior c d⟫ = ⟪a,c⟫*⟪b,d⟫ - ⟪a,d⟫*⟪b,c⟫ := by
  simp [exterior, point_dot]
  ring

theorem positive_compound (a b : α → V) :
    Positive (fun i j => ⟪a i,a j⟫*⟪b i,b j⟫ - ⟪a i,b j⟫*⟪b i,a j⟫) :=
  fun w => (positive_position (fun i => exterior (a i) (b i)) w).trans_eq
    (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (w i * w j * ·) (exterior_dot _ _ _ _))

def traceless (a b : V) (i j : Fin 3) : ℝ :=
  (a i * b j + b i * a j)/2 - if i = j then ⟪a,b⟫ / 3 else 0

set_option maxHeartbeats 2500000 in
theorem traceless_dot (a b c d : V) :
    (∑ i, ∑ j, traceless a b i j * traceless c d i j) =
      (⟪a,c⟫*⟪b,d⟫ + ⟪a,d⟫*⟪b,c⟫)/2 - ⟪a,b⟫*⟪c,d⟫/3 := by
  simp [Fin.sum_univ_three,traceless,point_dot]
  ring

theorem positive_traceless (a b : α → V) :
    Positive (fun i j => (⟪a i,a j⟫*⟪b i,b j⟫ + ⟪a i,b j⟫*⟪b i,a j⟫)/2 -
      ⟪a i,b i⟫*⟪a j,b j⟫/3) :=
  fun w =>
    have h : Positive (fun i j =>
        ∑ k, ∑ l, traceless (a i) (b i) k l * traceless (a j) (b j) k l) :=
      positive_sum fun k => positive_sum fun l =>
        positive_scalar fun i => traceless (a i) (b i) k l
    (h w).trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      congrArg (w i * w j * ·) (traceless_dot _ _ _ _))

theorem rank_eliminate (X : Quad) (c : ℝ) (u : ℝ) :
    u - c * (gram4 X).det = u := by rw [rank_identity,mul_zero,sub_zero]

end T22.Moment
