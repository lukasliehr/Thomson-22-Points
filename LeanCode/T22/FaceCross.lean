import T22.FaceCones

/-! Exit through an exterior edge when the two triangular regions are joined. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x y z : V}

theorem same_exit {x y p : V} (hx : Cone a b c x) (hy : ¬Cone a b c y)
    (ne : vol a b c ≠ 0) (sg : 0 ≤ vol y a b * vol c a b) (hxx : 0 < ⟪p,x⟫) (hxy : 0 < ⟪p,y⟫) :
    ∃ z, Side x y z ∧ 0 < ⟪p,z⟫ ∧ (Side b c z ∨ Side c a z) :=
  have ⟨r,s,t,hr,hs,ht,ex⟩ := hx
  have ⟨u,v,w,ey⟩ := span ne y
  have wn : 0 ≤ w :=
    have val : vol y a b = w*vol c a b :=
      by rw [ey]; simp [vol]; ring
    have hc : vol c a b ≠ 0 := (vol_cycle c a b).trans_ne ne
    nonneg_of_mul_nonneg_left (by linarith only [sg,congrArg (· * vol c a b) val]) (sq_pos_of_ne_zero hc)
  let line := fun p q i : ℝ => (1-i)*p+i*q
  let f := fun i : ℝ => min (line r u i) (line s v i)
  have hc : Continuous f := by unfold f line; fun_prop
  have h₀ : 0 ≤ f 0 := by simpa [f,line] using And.intro hr hs
  have h₁ : f 1 ≤ 0 := le_of_not_gt fun hb =>
    have hv : 0 < u ∧ 0 < v := by simpa [f,line] using hb
    hy ⟨u,v,w,hv.1.le,hv.2.le,wn,ey⟩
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

  have hp : 0 ≤ line r u i ∧ 0 ≤ line s v i := by simpa only [f,le_min_iff] using e.ge
  have ht' : 0 ≤ line t w i := add_nonneg (mul_nonneg ip ht) (mul_nonneg hi.1 wn)
  have hm : line r u i ≤ 0 ∨ line s v i ≤ 0 := by simpa only [f,min_le_iff] using e.le
  ⟨z,⟨1-i,i,ip,hi.1,rfl⟩,he,hm.elim
    (fun h => Or.inl ⟨_,_,hp.2,ht',by rw [ep,le_antisymm h hp.1,zero_smul,zero_add]⟩)
    (fun h => Or.inr ⟨_,_,ht',hp.1,by rw [ep,le_antisymm h hp.2,zero_smul,add_zero,add_comm]⟩)⟩

theorem Side.chain {u : V} (h : Side x y z) (k : Side z y u) : Side x y u :=
  have ⟨r,s,hr,hs,he⟩ := h
  have ⟨v,w,hv,hw,ht⟩ := k
  ⟨v*r,v*s+w,mul_nonneg hv hr,add_nonneg (mul_nonneg hv hs) hw,
   by rw [ht,he,smul_add,smul_smul,smul_smul,add_smul,add_assoc]⟩

theorem pair_exit {x y p : V} (hx : Cone a b c x)
    (hy : ¬Cone a b c y) (hy' : ¬Cone a b d y)
    (opp : vol c a b * vol d a b < 0)
    (hxx : 0 < ⟪p,x⟫) (hxy : 0 < ⟪p,y⟫) :
    ∃ z, Side x y z ∧ 0 < ⟪p,z⟫ ∧ (Side b c z ∨ Side c a z ∨ Side b d z ∨ Side d a z) :=
  have ne : vol a b c ≠ 0 := (vol_cycle c a b).symm.trans_ne (left_ne_zero_of_mul opp.ne)
  have ne' : vol a b d ≠ 0 := (vol_cycle d a b).symm.trans_ne (right_ne_zero_of_mul opp.ne)
  if sg : 0 ≤ vol y a b * vol c a b then
    have ⟨z,hz,hp,hc⟩ := same_exit hx hy ne sg hxx hxy
    ⟨z,hz,hp,hc.imp_right Or.inl⟩
  else
    have ⟨z,hz,hp,hc⟩ := exit hx hy ne hxx hxy
    hc.elim (fun hab =>
      have sg' : 0 ≤ vol y a b * vol d a b :=
        nonneg_of_mul_nonneg_left (by linarith only [mul_pos_of_neg_of_neg (lt_of_not_ge sg) opp])
          (sq_pos_of_ne_zero (left_ne_zero_of_mul opp.ne))
      have ⟨u,hu,hp',h'⟩ := same_exit hab.plus hy' ne' sg' hp hxy
      ⟨u,hz.chain hu,hp',Or.inr (Or.inr h')⟩)
      fun e => ⟨z,hz,hp,e.imp_right Or.inl⟩

end T22.FaceDraw
