import T22.FaceAzimuth
import T22.FaceStrong
import T22.FaceSectorOrder
import T22.LocalStrongFaces

/-! Actual azimuths with positive increments in the same sense as
the three-dimensional determinant. -/
namespace T22.Strong.Polar
open Real Finset Submodule FaceDraw Drawing Drawing.Angle
open scoped RealInnerProductSpace
noncomputable section

def e₀ : V := !₂[1,0,0]
def e₁ : V := !₂[0,1,0]

theorem split (x : V) : x = x 0 • e₀ + x 1 • e₁ + x 2 • pole :=
  PiLp.ext fun i => by fin_cases i <;> simp [e₀, e₁, pole]

def orientation (g : V ≃ₗᵢ[ℝ] V) := vol (g e₀) (g e₁) (g pole)

private theorem expand (g : V ≃ₗᵢ[ℝ] V) (x : V) :
    g x = x 0 • g e₀ + x 1 • g e₁ + x 2 • g pole :=
  (congrArg g (split x)).trans (by rw [map_add,map_add,map_smul,map_smul,map_smul])

set_option maxHeartbeats 1200000 in
theorem vol_map (g : V ≃ₗᵢ[ℝ] V) (x y z : V) :
    vol (g x) (g y) (g z) = orientation g * vol x y z := by
  rw [expand g x,expand g y,expand g z]
  simp only [vol,orientation,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem orientation_ne (g : V ≃ₗᵢ[ℝ] V) : orientation g ≠ 0 :=
  have hz : orientation g ^ 2 = 1 := by
    rw [orientation,detGram]
    simp only [g.inner_map_map,Face.inner_xyz]
    norm_num [show e₀ 2 = 0 from rfl,show e₁ 2 = 0 from rfl,show pole 2 = 1 from rfl,
      show e₀ 0 = 1 from rfl,show e₁ 0 = 0 from rfl,show pole 0 = 0 from rfl,
      show e₀ 1 = 0 from rfl,show e₁ 1 = 1 from rfl,show pole 1 = 0 from rfl]
  fun h => by rw [h] at hz; norm_num at hz

theorem sine {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    vol pole x y = rad (x 2)*rad (y 2)*sin ((xy y).arg-(xy x).arg) := by
  rw [rad,rad,← radial hx,← radial hy,← Complex.norm_def,← Complex.norm_def,
    Real.sin_sub, mul_sub]
  have eq : ∀ u v a b : ℝ, u*v*(a*b) = u*b*(v*a) := by intros; ring
  rw [eq ‖xy x‖ ‖xy y‖,eq ‖xy x‖ ‖xy y‖,Complex.norm_mul_cos_arg,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg,Complex.norm_mul_sin_arg]
  simp [vol,pole,xy]

structure Chart (Y : Config) (k : Fin 22) where
  φ : Fin 22 → ℝ
  width : ∀ i j, φ i < φ j + 2*π
  coslaw : ∀ i j, ⟪Y i,Y j⟫ = prodAt ⟪Y k,Y i⟫ ⟪Y k,Y j⟫ (φ j - φ i)
  δ : ℝ
  sinlaw : ∀ i j,
    |δ| * vol (Y k) (Y i) (Y j) =
      rad ⟪Y k,Y i⟫ * rad ⟪Y k,Y j⟫ * sin (φ j - φ i)
  ne : δ ≠ 0
theorem chart {Y : Config} (hy : admissible Y) (k : Fin 22) : Nonempty (Chart Y k) :=
  let g := Submodule.reflection (ℝ ∙ (Y k-pole))ᗮ
  have hg : g (Y k) = pole := Submodule.reflection_sub ((hy.2 k).trans pole_unit.symm)
  have hu (i) : ‖g (Y i)‖ = 1 := (g.norm_map _).trans (hy.2 i)
  have he (i) : g (Y i) 2 = ⟪Y k,Y i⟫ :=
    (z_coord (g (Y i))).symm.trans ((congrArg (fun y => ⟪y,g (Y i)⟫) hg.symm).trans
      (g.inner_map_map _ _))
  let θ := fun i => (xy (g (Y i))).arg
  have hw (i j) : θ i < θ j + 2*π := Complex.arg_lt_arg_add_two_pi _ _
  have hc (i j) : ⟪Y i,Y j⟫ = prodAt ⟪Y k,Y i⟫ ⟪Y k,Y j⟫ (θ i-θ j) := by
    simpa only [he,θ,g.inner_map_map] using polar_product (hu i) (hu j)
  have hs (i j) : orientation g * vol (Y k) (Y i) (Y j) =
      rad ⟪Y k,Y i⟫ * rad ⟪Y k,Y j⟫ * sin (θ j-θ i) := by
    rw [← vol_map,hg, sine (hu i) (hu j), he, he]
  if h : 0 ≤ orientation g then
    ⟨⟨θ,hw,fun i j => by rw [hc,prodAt,prodAt,← neg_sub (θ i),Real.cos_neg],
      orientation g,fun i j => by rw [abs_of_nonneg h,hs],orientation_ne _⟩⟩
  else
    ⟨⟨fun i => -θ i,fun i j => by linarith only [hw j i],
      fun i j => by rw [neg_sub_neg,hc],orientation g,
      fun i j => by rw [abs_of_neg (lt_of_not_ge h),neg_mul,hs,neg_sub_neg,← neg_sub (θ j),
        Real.sin_neg,mul_neg],orientation_ne _⟩⟩

end
end T22.Strong.Polar
