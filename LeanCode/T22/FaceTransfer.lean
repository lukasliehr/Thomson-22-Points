import T22.FaceReduction

/-!
# Cover transfer to an individual cell

Apply the squared norm formula to both intersecting chords. A single
quadratic proves the strict angle comparison without inverse trigonometry.
-/
noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace T22.Drawing

structure Segment (a b z : V) where
  t : ℝ
  t0 : 0 ≤ t
  t1 : t ≤ 1
  r : ℝ
  pos : 0 < r
  repr : r • z = t • a + (1-t) • b

namespace Segment
variable {a b x y z : V}

theorem norm_sq (u : Segment a b z) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1) :
    u.r^2 = 1 - 2*(1-⟪a,b⟫)*u.t*(1-u.t) := by
  have e := congrArg (fun v : V => ⟪v,v⟫) u.repr
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,ha,hb,hz,mul_one,sq_abs,real_inner_comm a b] at e
  linarith only [e]

theorem bound (u : Segment a b z) {l : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1)
    (hab : l ≤ ⟪a,b⟫) : 1 - 2*(1-l)*u.t*(1-u.t) ≤ u.r^2 :=
  have em := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab u.t0)
    (sub_nonneg.mpr u.t1)
  by linarith only [em,u.norm_sq ha hb hz]

theorem bound_inner (u : Segment a b z) {l : ℝ} (ha : ⟪x,a⟫ ≤ l) (hb : ⟪x,b⟫ ≤ l) :
    u.r*⟪x,z⟫ ≤ l :=
  calc
    _ = ⟪x,u.r • z⟫ := (real_inner_smul_right _ _ _).symm
    _ = u.t*⟪x,a⟫+(1-u.t)*⟪x,b⟫ := by rw [u.repr,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    _ ≤ u.t*l+(1-u.t)*l := add_le_add (mul_le_mul_of_nonneg_left ha u.t0)
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr u.t1))
    _ = _ := by ring

theorem separates (u : Segment a b z) (v : Segment x y z)
    (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ab : 0.475 ≤ ⟪a,b⟫) (xa : ⟪x,a⟫ ≤ 0.817) (xb : ⟪x,b⟫ ≤ 0.817)
    (ya : ⟪y,a⟫ ≤ 0.795) (yb : ⟪y,b⟫ ≤ 0.795)
    (xy : 0.817 ≤ ⟪x,y⟫) : False :=
  have us : 0.7375 ≤ u.r^2 := by linarith only [u.bound ha hb hz ab,sq_nonneg (u.t-0.5)]
  have vs := v.bound hx hy hz xy
  have ax := mul_le_mul_of_nonneg_left (u.bound_inner xa xb) v.t0
  have ay := mul_le_mul_of_nonneg_left (u.bound_inner ya yb) (sub_nonneg.mpr v.t1)
  have hh : u.r*v.r ≤ v.t*0.817+(1-v.t)*0.795 :=
    have e : v.r = v.t*⟪x,z⟫+(1-v.t)*⟪y,z⟫ :=
      calc
        _ = ⟪v.r • z,z⟫ := by simp [real_inner_smul_left,hz]
        _ = _ := by rw [v.repr,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    by linarith only [ax,ay,congrArg (u.r * ·) e]
  have lo := (mul_le_mul_of_nonneg_left vs (by norm_num : (0:ℝ) ≤ 0.7375)).trans
    (mul_le_mul_of_nonneg_right us (sq_nonneg _))
  have hi := pow_le_pow_left₀ (mul_pos u.pos v.pos).le hh 2
  by linarith only [lo,hi,sq_nonneg (0.538882*v.t - 0.304905)]

end Segment

/-- Any short path to an outside particle at product above the threshold
meets one of the sides of this cell. -/
def Boundary (Y : Config) (S : Finset Label) (x : V) :=
  ∀ k ∉ S, 0.817 < ⟪x,Y k⟫ →
    ∃ i ∈ S, ∃ j ∈ S, 0.475 ≤ ⟪Y i,Y j⟫ ∧
    ∃ z, ‖z‖ = 1 ∧ Nonempty (Segment (Y i) (Y j) z) ∧ Nonempty (Segment x (Y k) z)

theorem transfer {Y : Config} {S : Finset Label} {x : V} (ha : admissible Y)
    (g : Gaps Y) (c : Cover Y) (hx : ‖x‖ = 1) (w : Boundary Y S x) :
    ∃ i ∈ S, 0.817 < ⟪x,Y i⟫ :=
  Classical.byContradiction fun hn =>
    have ⟨k,hk⟩ := c x hx
    have out : k ∉ S := fun h => hn ⟨k,h,hk⟩
    have ⟨i,hi,j,hj,ab,_,hz,⟨u⟩,⟨v⟩⟩ := w k out hk
    u.separates v hz (ha.2 i) (ha.2 j) hx (ha.2 k) ab
      (le_of_not_gt fun h => hn ⟨i,hi,h⟩)
      (le_of_not_gt fun h => hn ⟨j,hj,h⟩)
      (g.cap k i (fun e => out (e.symm ▸ hi))).le
      (g.cap k j (fun e => out (e.symm ▸ hj))).le hk.le

end T22.Drawing
