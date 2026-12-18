import T22.FaceLinear

/-! Exit of a positive path from a cone. We do not have to locate the
earliest crossing. Any zero of the least coefficient gives a boundary
point with both remaining coefficients nonnegative. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x y z : V}

def Cone (a b c x : V) : Prop :=
  ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ x = r • a + s • b + t • c

def Side (a b x : V) : Prop :=
  ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ x = r • a + s • b

theorem Side.swap (h : Side a b x) : Side b a x :=
  have ⟨r,s,hr,hs,e⟩ := h
  ⟨s,r,hs,hr,e.trans (add_comm _ _)⟩

theorem Side.plus (h : Side a b x) : Cone a b c x :=
  have ⟨r,s,hr,hs,e⟩ := h
  ⟨r,s,0,hr,hs,le_rfl,by rw [zero_smul,add_zero,e]⟩

theorem Side.strict (h : Side a b x) (ne : x ≠ 0) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 < r+s ∧ x = r • a + s • b :=
  have ⟨r,s,hr,hs,e⟩ := h
  have hp : 0 < r+s := lt_of_not_ge fun hn => ne
    (by rw [e,show r=0 by linarith,show s=0 by linarith,zero_smul,zero_smul,zero_add])
  ⟨r,s,hr,hs,hp,e⟩

theorem Side.normalize (h : Side a b x) (ne : x ≠ 0) : Nonempty (Segment a b (‖x‖⁻¹ • x)) :=
  have ⟨r,s,hr,hs,hp,e⟩ := h.strict ne
  have hn := norm_pos_iff.mpr ne
  ⟨⟨r/(r+s),div_nonneg hr hp.le,(div_le_one hp).mpr (le_add_of_nonneg_right hs),
    ‖x‖/(r+s),div_pos hn hp,
    by rw [smul_smul,show ‖x‖/(r+s)*‖x‖⁻¹ = (r+s)⁻¹ by field_simp,
        e,smul_add,smul_smul,smul_smul]; congr 2 <;> field_simp; ring⟩⟩

theorem pos_path {p : V} (hz : 0 < ⟪p,z⟫) : z ≠ 0 :=
  fun he => by simp [he] at hz

theorem exit {x y p : V} (hx : Cone a b c x) (hy : ¬Cone a b c y)
    (ne : vol a b c ≠ 0) (hxx : 0 < ⟪p,x⟫) (hxy : 0 < ⟪p,y⟫) :
    ∃ z, Side x y z ∧ 0 < ⟪p,z⟫ ∧ (Side a b z ∨ Side b c z ∨ Side c a z) :=
  have ⟨r,s,t,hr,hs,ht,ex⟩ := hx
  have ⟨u,v,w,ey⟩ := span ne y
  let line := fun p q i : ℝ => (1-i)*p+i*q
  let f := fun i : ℝ => min (line r u i) (min (line s v i) (line t w i))
  have hc : Continuous f := by unfold f line; fun_prop
  have h₀ : 0 ≤ f 0 := by simpa [f,line] using And.intro hr (And.intro hs ht)
  have h₁ : f 1 ≤ 0 := le_of_not_gt fun hb =>
    have hv : 0 < u ∧ 0 < v ∧ 0 < w := by simpa [f,line] using hb
    hy ⟨u,v,w,hv.1.le,hv.2.1.le,hv.2.2.le,ey⟩
  have ⟨i,hi,e⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨h₁,h₀⟩)
  let z := (1-i) • x+i • y
  have ep : z = line r u i • a + line s v i • b + line t w i • c := by
    rw [show z = (1-i) • x+i • y from rfl, ex,ey]
    unfold line
    module
  have ip := sub_nonneg.mpr hi.2
  have he : 0 < ⟪p,z⟫ :=
    have h₀ : 0 < 1-i ∨ 0 < i := or_iff_not_imp_left.mpr fun _ => by linarith
    by rw [show z = (1-i) • x+i • y from rfl,inner_add_right,real_inner_smul_right,real_inner_smul_right]
       exact h₀.elim (fun h => add_pos_of_pos_of_nonneg (mul_pos h hxx) (mul_nonneg hi.1 hxy.le))
         (fun h => add_pos_of_nonneg_of_pos (mul_nonneg ip hxx.le) (mul_pos h hxy))
  have hp : 0 ≤ line r u i ∧ 0 ≤ line s v i ∧ 0 ≤ line t w i :=
    by simpa only [f,le_min_iff] using e.ge
  have hm : line r u i ≤ 0 ∨ line s v i ≤ 0 ∨ line t w i ≤ 0 :=
    by simpa only [f,min_le_iff] using e.le
  ⟨z,⟨1-i,i,ip,hi.1,rfl⟩,he,hm.elim
    (fun h => Or.inr (Or.inl ⟨_,_,hp.2.1,hp.2.2,by rw [ep,le_antisymm h hp.1,zero_smul,zero_add]⟩))
    (fun h => h.elim
      (fun h => Or.inr (Or.inr ⟨_,_,hp.2.2,hp.1,by rw [ep,le_antisymm h hp.2.1,zero_smul,add_zero,add_comm]⟩))
      (fun h => Or.inl ⟨_,_,hp.1,hp.2.1,by rw [ep,le_antisymm h hp.2.2,zero_smul,add_zero]⟩))⟩

end T22.FaceDraw
