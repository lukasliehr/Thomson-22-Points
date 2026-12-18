import T22.FaceCharge

/-! The supporting plane supplies the Gram height, and its inequality
at the opposite corner cancels the two signed slope charges. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.FaceDraw Real
namespace T22.Drawing.Filter
variable {a b c f n : V} {d : ℝ}

theorem difference (a b c : V) : vol a (b-a) (c-a) = vol a b c := by
  simp [vol]
  ring

theorem dual_plane (hn : ‖n‖ = 1) (na : ⟪n,a⟫ = d) (nb : ⟪n,b⟫ = d) (nc : ⟪n,c⟫ = d) :
    vol n (b-a) (c-a) * d = vol a b c :=
  have h := congrArg (fun z => ⟪n,z⟫) (volume_relation n a (b-a) (c-a))
  by
    simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,na,nb,nc,
      difference,sub_self,mul_zero,one_pow,mul_one] at h
    exact sub_eq_zero.mp h

theorem gram_vol (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    vol a b c ^ 2 = gram ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ :=
  by rw [detGram,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,ha,hb,hc,gram]; ring

theorem area (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hn : ‖n‖ = 1) (na : ⟪n,a⟫ = d) (nb : ⟪n,b⟫ = d) (nc : ⟪n,c⟫ = d) :
    vol n (b-a) (c-a) ^ 2 = 4*(1-⟪a,c⟫)*(1-⟪b,c⟫)-S ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ ^ 2 :=
  by
    rw [detGram]
    simp only [inner_sub_right,inner_sub_left,real_inner_self_eq_norm_sq n,real_inner_self_eq_norm_sq a,
      real_inner_self_eq_norm_sq b,real_inner_self_eq_norm_sq c,real_inner_comm a b,
      real_inner_comm a c,hn,ha,hb,hc,na,nb,nc,S]
    ring

theorem nonneg (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hn : ‖n‖ = 1) (hd : 0.817 < d) (na : ⟪n,a⟫ = d) (nb : ⟪n,b⟫ = d) (nc : ⟪n,c⟫ = d) :
    0 ≤ margin ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ :=
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hd.le 2)
    (sq_nonneg (vol n (b-a) (c-a)))
  by
    rw [margin,← gram_vol ha hb hc,← area ha hb hc hn na nb nc,← dual_plane hn na nb nc,mul_pow]
    exact sub_nonneg.mpr ((mul_comm _ _).le.trans h)

theorem balance (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : 0 < 1+⟪a,b⟫)
    (hd : 0.817 < d) (na : ⟪n,a⟫ = d) (nb : ⟪n,b⟫ = d) (nc : ⟪n,c⟫ = d) (nf : ⟪n,f⟫ ≤ d)
    (hu : 0 < vol a b c) (hv : 0 < vol a f b) :
    0 ≤ S ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ / vol a b c + S ⟪a,b⟫ ⟪a,f⟫ ⟪b,f⟫ / vol a f b :=
  let m := ((1+⟪a,b⟫)/d) • n - (a+b)
  have dp : 0 < d := by linarith only [hd]
  have val (x) : ⟪m,x⟫ = (1+⟪a,b⟫)/d*⟪n,x⟫-(⟪a,x⟫+⟪b,x⟫) :=
    by simp only [m,inner_sub_left,inner_add_left,real_inner_smul_left]
  have ma : ⟪m,a⟫ = 0 :=
    by rw [val,na,real_inner_self_eq_norm_sq,ha,one_pow,real_inner_comm a b,div_mul_cancel₀ _ dp.ne',sub_self]
  have mb : ⟪m,b⟫ = 0 :=
    by rw [val,nb,real_inner_self_eq_norm_sq,hb,one_pow,div_mul_cancel₀ _ dp.ne',add_comm,sub_self]
  have mc : ⟪m,c⟫ = S ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ :=
    by rw [val,nc,div_mul_cancel₀ _ dp.ne',S]; ring
  have mf : ⟪m,f⟫ ≤ S ⟪a,b⟫ ⟪a,f⟫ ⟪b,f⟫ :=
    by rw [val,S]; linarith only [mul_le_mul_of_nonneg_left nf (div_pos hp dp).le,div_mul_cancel₀ (1+⟪a,b⟫) dp.ne']
  have h := congrArg (fun z => ⟪m,z⟫) (volume_relation c f a b)
  by
    simp only [inner_sub_right,real_inner_smul_right,ma,mb,mc,mul_zero,sub_self,
      vol_cycle c a b, vol_cycle f a b, vol_swap a b f] at h
    rw [div_add_div _ _ hu.ne' hv.ne']
    exact div_nonneg (by linarith only [h,mul_le_mul_of_nonneg_left mf hu.le]) (mul_pos hu hv).le

end T22.Drawing.Filter
