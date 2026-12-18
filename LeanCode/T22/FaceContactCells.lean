import T22.FaceCross

/-! Each contact triangle has height above 0.817. The lower bound
for its Gram determinant follows from a common secant on each square. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x y z : V} {Y : Config} {i j k l : L}

theorem det_bound {x y z : ℝ}
    (hx : 0.475 ≤ x) (hy : 0.475 ≤ y) (hz : 0.475 ≤ z)
    (ux : x ≤ 0.795) (uy : y ≤ 0.795) (uz : z ≤ 0.795) :
    0 < 1+2*x*y*z-x^2-y^2-z^2 :=
  have nn (u : ℝ) (a : 0.475 ≤ u) : 0 ≤ u := le_trans (by norm_num) a
  have sec (u : ℝ) (a : 0.475 ≤ u) (b : u ≤ 0.795) := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  have h := mul_le_mul uy uz (nn _ hz) (by norm_num)
  have x₀ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ux)
  have y₀ := mul_le_mul_of_nonneg_left uz (sub_nonneg.mpr uy)
  by linarith only [sec _ hx ux,sec _ hy uy,sec _ hz uz,x₀,y₀,ux,uy,uz]

theorem tri_vol (ha : admissible Y) (g : Gaps Y) (ij : Adj Y i j) (ik : Adj Y i k)
    (jk : Adj Y j k) : vol (Y i) (Y j) (Y k) ≠ 0 :=
  have h := det_bound (adj_bound ij) (adj_bound ik) (adj_bound jk)
    (g.cap _ _ (adj_ne ij)).le (g.cap _ _ (adj_ne ik)).le (g.cap _ _ (adj_ne jk)).le
  have e := detGram (Y i) (Y j) (Y k)
  fun hz => by
    simp only [real_inner_self_eq_norm_sq,ha.2,hz] at e
    linarith only [h,e]

theorem not_in_tri (ha : admissible Y) (g : Gaps Y) (t : Three Y i j k l) :
    ¬Cone (Y i) (Y j) (Y k) (Y l) :=
  fun ⟨r,s,v,hr,hs,hv,e⟩ =>
    three_apart ha g t r s v 1 hr hs hv zero_le_one (by linarith)
      (by rw [← e,one_smul,add_neg_cancel])

theorem boundary_of_side {S : Finset Label} (hi : i ∈ S) (hj : j ∈ S) (ij : Adj Y i j)
    (u : Side (Y i) (Y j) z) (v : Side x y z) (ne : z ≠ 0) :
    ∃ i ∈ S, ∃ j ∈ S, 0.475 ≤ ⟪Y i,Y j⟫ ∧
      ∃ z, ‖z‖ = 1 ∧ Nonempty (Segment (Y i) (Y j) z) ∧ Nonempty (Segment x y z) :=
  ⟨i,hi,j,hj,adj_bound ij,_,by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)],u.normalize ne,v.normalize ne⟩

theorem center_mem (u : Center a b c) (r s t : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (e : u.d • u.n = r • a+s • b+t • c) : Cone a b c u.n :=
  have h := (inv_pos.mpr u.pos).le
  ⟨u.d⁻¹*r,u.d⁻¹*s,u.d⁻¹*t,mul_nonneg h hr,mul_nonneg h hs,mul_nonneg h ht,
   by rw [mul_smul,mul_smul,mul_smul,← smul_add,← smul_add,← e,inv_smul_smul₀ u.pos.ne']⟩

theorem unit_pos (h : ‖x‖ = 1) : 0 < ⟪x,x⟫ := by simp [h]

theorem triangle (ha : admissible Y) (g : Gaps Y) (cov : Cover Y) : TrianglesHigh Y :=
  triangle_height ha g cov fun i j k ij ik jk =>
    have ne := tri_vol ha g ij ik jk
    have ⟨u⟩ := center_exists ne
    ⟨⟨u,fun r s t hr hs ht _ e l hl h =>
      have out : ¬Cone (Y i) (Y j) (Y k) (Y l) :=
        not_in_tri ha g ⟨ij,ik,jk, fun eq => hl (by simp [eq]),fun eq => hl (by simp [eq]),
          fun eq => hl (by simp [eq])⟩
      have ⟨_,h₁,h₂,h₃⟩ := exit (center_mem u r s t hr hs ht e) out ne (unit_pos u.unit)
        (lt_trans (by norm_num) h)
      h₃.elim
        (fun p => boundary_of_side (by simp) (by simp) ij p h₁ (pos_path h₂))
        (fun q => q.elim
          (fun p => boundary_of_side (by simp) (by simp) jk p h₁ (pos_path h₂))
          (fun p => boundary_of_side (by simp) (by simp) (back ik) p h₁ (pos_path h₂)))⟩⟩

end T22.FaceDraw
