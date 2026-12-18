import T22.FaceDrawMap
import T22.FaceRegions
import T22.FaceDet

/-! Plane coordinates and positive-cone tests for the original points. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x y z : V}

theorem volLin (x y z : V) (r s : ℝ) (a b : V) :
    vol (r • x + s • y + z) a b = r*vol x a b+s*vol y a b+vol z a b := by
  simp [vol]
  ring

theorem dual (a b c x : V) :
    vol a b c • x = vol x b c • a + vol x c a • b + vol x a b • c :=
  ext_inner_left ℝ fun v => by
    simpa only [inner_add_right,real_inner_smul_right] using! Face.cramer v x a b c

theorem span (ne : vol a b c ≠ 0) (x : V) :
    ∃ r s t : ℝ, x = r • a + s • b + t • c :=
  ⟨(vol a b c)⁻¹ * vol x b c,(vol a b c)⁻¹ * vol x c a,(vol a b c)⁻¹ * vol x a b,
    by rw [mul_smul,mul_smul,mul_smul,← smul_add,← smul_add,← dual,inv_smul_smul₀ ne]⟩

theorem detGram (x y z : V) : vol x y z ^ 2 =
    ⟪x,x⟫ * ⟪y,y⟫ * ⟪z,z⟫ + 2 * ⟪x,y⟫ * ⟪x,z⟫ * ⟪y,z⟫ -
    ⟪x,x⟫ * ⟪y,z⟫^2 - ⟪y,y⟫*⟪x,z⟫^2 - ⟪z,z⟫*⟪x,y⟫^2 := by
  simp only [Face.inner_xyz,vol]
  ring

theorem center_exists (ne : vol a b c ≠ 0) : Nonempty (Center a b c) :=
  let w := (vol a b c)⁻¹ • (Face.vec b c + Face.vec c a + Face.vec a b)
  have val (u : V) : ⟪w,u⟫ = (vol a b c)⁻¹ * (Face.det u b c + Face.det u c a + Face.det u a b) :=
    by simp only [w,real_inner_smul_left,inner_add_left,Face.cross_dot]
  have wa : ⟪w,a⟫ = 1 := (val a).trans ((congrArg ((vol a b c)⁻¹ * ·)
    (Face.det_left _ _ _)).trans (inv_mul_cancel₀ ne))
  have wb : ⟪w,b⟫ = 1 := (val b).trans ((congrArg ((vol a b c)⁻¹ * ·)
    (Face.det_mid _ _ _)).trans (inv_mul_cancel₀ ne))
  have wc : ⟪w,c⟫ = 1 := (val c).trans ((congrArg ((vol a b c)⁻¹ * ·)
    (Face.det_right _ _ _)).trans (inv_mul_cancel₀ ne))
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr fun e => zero_ne_one
    ((inner_zero_left a).symm.trans (e ▸ wa))
  let k := ‖w‖⁻¹
  let n := k • w
  have hu : ‖n‖ = 1 := by rw [show n = k • w from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hw).le,inv_mul_cancel₀ hw.ne']
  have ha : ⟪n,a⟫ = k := by rw [show n = k • w from rfl,real_inner_smul_left,wa,mul_one]
  have hb : ⟪n,b⟫ = k := by rw [show n = k • w from rfl,real_inner_smul_left,wb,mul_one]
  have hc : ⟪n,c⟫ = k := by rw [show n = k • w from rfl,real_inner_smul_left,wc,mul_one]
  have ⟨r,s,t,h⟩ := span ne (k • n)
  have ht : r+s+t = 1 :=
    have e := congrArg (fun p => ⟪n,p⟫) h
    by
      simp only [inner_add_right,real_inner_smul_right,ha,hb,hc,real_inner_self_eq_norm_sq,hu] at e
      exact mul_right_cancel₀ (show k ≠ 0 from (inv_pos.mpr hw).ne') (by linarith only [e] : (r+s+t)*k=1*k)
  ⟨⟨n,k,hu,inv_pos.mpr hw,ha,hb,hc,r,s,t,ht,h⟩⟩

end T22.FaceDraw
