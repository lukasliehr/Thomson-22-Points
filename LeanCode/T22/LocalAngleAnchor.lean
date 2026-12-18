import T22.LocalAngleDerivative

/-! At the middle of the contact cube the angle is arccos(127/327).
Use eleven doublings, starting inside the fourth-order cosine enclosure. -/
namespace T22.Strong.Model
open Real Finset
noncomputable section

private theorem double {l u x l' u' x' : ℝ} (h : l ≤ cos x ∧ cos x ≤ u)
    (hl : 0 ≤ l) (ha : l' ≤ 2*l^2-1) (hb : 2*u^2-1 ≤ u') (he : x' = 2*x) :
    l' ≤ cos x' ∧ cos x' ≤ u' :=
  by
    rw [he,cos_two_mul]
    exact ⟨by linarith only [ha,pow_le_pow_left₀ hl h.1 2],
      by linarith only [hb,pow_le_pow_left₀ (hl.trans h.1) h.2 2]⟩

set_option maxHeartbeats 1300000
private theorem bound0 : (127:ℝ)/327 ≤ cos (11719241/10^7) :=
  have h0 : 999999836277229424/10^18 ≤ cos ((11719241/10^7:ℝ)/2048) ∧
      cos ((11719241/10^7:ℝ)/2048) ≤ 999999836277240598/10^18 :=
    have e := Real.cos_bound (x := (11719241/10^7:ℝ)/2048) (by norm_num)
    by norm_num at e; exact abs_le.mp e |>.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
  have h1 : 999999345108971305/10^18 ≤ cos ((11719241/10^7:ℝ)/1024) ∧
      cos ((11719241/10^7:ℝ)/1024) ≤ 999999345109016003/10^18 :=
    double h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 999997380436742983/10^18 ≤ cos ((11719241/10^7:ℝ)/512) ∧
      cos ((11719241/10^7:ℝ)/512) ≤ 999997380436921777/10^18 :=
    double h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 999989521760696154/10^18 ≤ cos ((11719241/10^7:ℝ)/256) ∧
      cos ((11719241/10^7:ℝ)/256) ≤ 999989521761411330/10^18 :=
    double h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 999958087262371612/10^18 ≤ cos ((11719241/10^7:ℝ)/128) ∧
      cos ((11719241/10^7:ℝ)/128) ≤ 999958087265232288/10^18 :=
    double h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : 999832352562841598/10^18 ≤ cos ((11719241/10^7:ℝ)/64) ∧
      cos ((11719241/10^7:ℝ)/64) ≤ 999832352574283824/10^18 :=
    double h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : 999329466462692762/10^18 ≤ cos ((11719241/10^7:ℝ)/32) ∧
      cos ((11719241/10^7:ℝ)/32) ≤ 999329466508453995/10^18 :=
    double h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : 997318765081220354/10^18 ≤ cos ((11719241/10^7:ℝ)/16) ∧
      cos ((11719241/10^7:ℝ)/16) ≤ 997318765264142550/10^18 :=
    double h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : 989289438366260781/10^18 ≤ cos ((11719241/10^7:ℝ)/8) ∧
      cos ((11719241/10^7:ℝ)/8) ≤ 989289439095987738/10^18 :=
    double h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : 957387185726063376/10^18 ≤ cos ((11719241/10^7:ℝ)/4) ∧
      cos ((11719241/10^7:ℝ)/4) ≤ 957387188613708064/10^18 :=
    double h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : 833180446784943536/10^18 ≤ cos ((11719241/10^7:ℝ)/2) ∧
      cos ((11719241/10^7:ℝ)/2) ≤ 833180457843319640/10^18 :=
    double h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : 388379313809516253/10^18 ≤ cos ((11719241/10^7:ℝ)/1) ∧
      cos ((11719241/10^7:ℝ)/1) ≤ 388379350664007472/10^18 :=
    double h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by rw [div_one] at h11; linarith only [h11.1]

private theorem bound1 : cos (11719244/10^7) ≤ (127:ℝ)/327 :=
  have h0 : 999999836277145602/10^18 ≤ cos ((11719244/10^7:ℝ)/2048) ∧
      cos ((11719244/10^7:ℝ)/2048) ≤ 999999836277156776/10^18 :=
    have e := Real.cos_bound (x := (11719244/10^7:ℝ)/2048) (by norm_num)
    by norm_num at e; exact abs_le.mp e |>.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
  have h1 : 999999345108636017/10^18 ≤ cos ((11719244/10^7:ℝ)/1024) ∧
      cos ((11719244/10^7:ℝ)/1024) ≤ 999999345108680715/10^18 :=
    double h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 999997380435401832/10^18 ≤ cos ((11719244/10^7:ℝ)/512) ∧
      cos ((11719244/10^7:ℝ)/512) ≤ 999997380435580626/10^18 :=
    double h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 999989521755331564/10^18 ≤ cos ((11719244/10^7:ℝ)/256) ∧
      cos ((11719244/10^7:ℝ)/256) ≤ 999989521756046740/10^18 :=
    double h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 999958087240913477/10^18 ≤ cos ((11719244/10^7:ℝ)/128) ∧
      cos ((11719244/10^7:ℝ)/128) ≤ 999958087243774153/10^18 :=
    double h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : 999832352477012655/10^18 ≤ cos ((11719244/10^7:ℝ)/64) ∧
      cos ((11719244/10^7:ℝ)/64) ≤ 999832352488454881/10^18 :=
    double h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : 999329466119434546/10^18 ≤ cos ((11719244/10^7:ℝ)/32) ∧
      cos ((11719244/10^7:ℝ)/32) ≤ 999329466165195779/10^18 :=
    double h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : 997318763709108155/10^18 ≤ cos ((11719244/10^7:ℝ)/16) ∧
      cos ((11719244/10^7:ℝ)/16) ≤ 997318763892030351/10^18 :=
    double h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : 989289432892527809/10^18 ≤ cos ((11719244/10^7:ℝ)/8) ∧
      cos ((11719244/10^7:ℝ)/8) ≤ 989289433622254765/10^18 :=
    double h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : 957387164065638565/10^18 ≤ cos ((11719244/10^7:ℝ)/4) ∧
      cos ((11719244/10^7:ℝ)/4) ≤ 957387166953283234/10^18 :=
    double h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : 833180363835291869/10^18 ≤ cos ((11719244/10^7:ℝ)/2) ∧
      cos ((11719244/10^7:ℝ)/2) ≤ 833180374893667649/10^18 :=
    double h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : 388379037361418668/10^18 ≤ cos ((11719244/10^7:ℝ)/1) ∧
      cos ((11719244/10^7:ℝ)/1) ≤ 388379074215905138/10^18 :=
    double h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by rw [div_one] at h11; linarith only [h11.2]


theorem center_limits :
    11719241/10^7 ≤ Strong.angle 0.635 0.635 0.635 ∧
    Strong.angle 0.635 0.635 0.635 ≤ 11719244/10^7 :=
  have hc : Strong.angle 0.635 0.635 0.635 = arccos (127/327) := by
    rw [Strong.angle,mul_self_sqrt (by norm_num)]
    norm_num
  have ha := Real.arccos_le_arccos bound0
  have hb := Real.arccos_le_arccos bound1
  by
    rw [arccos_cos (by norm_num) (by linarith only [pi_gt_three])] at ha hb
    exact hc.symm ▸ And.intro ha hb

set_option maxRecDepth 40000
theorem g_center_raw : g.calc 3 0 0 0 = 21111510537824976 := by decide +kernel
theorem h_center_raw : h.calc 3 0 0 0 = 32757743109791711 := by decide +kernel

theorem center_val {t : Tensor} {n : ℤ} (e : t.calc 3 0 0 0 = n) :
    t.real 0.635 0.635 0.635 = (n:ℝ)/2^54 :=
  have h0 : unit 0.635 = 0 := by norm_num [unit]
  have ev := congrArg (Int.castRingHom ℝ) ((t.calc_eq 3 0 0 0).symm.trans e)
  by simpa only [Tensor.real,h0,Tensor.map_val,map_zero,Int.coe_castRingHom]
       using congrArg (· / 2^54) ev

theorem g_center :
    |g.real 0.635 0.635 0.635 - Strong.angle 0.635 0.635 0.635| ≤ 1/5000000 :=
  by
    rw [center_val g_center_raw]
    norm_num
    exact abs_le.mpr ⟨by linarith only [center_limits.2],by linarith only [center_limits.1]⟩

theorem h_center :
    |Real.sqrt (1+2*0.635*0.635*0.635-0.635^2-0.635^2-0.635^2) *
        h.real 0.635 0.635 0.635 - 1| ≤ 1/1000000000 :=
  have ha : 0.5499279498 ≤ Real.sqrt (1+2*0.635*0.635*0.635-0.635^2-0.635^2-0.635^2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hb : Real.sqrt (1+2*0.635*0.635*0.635-0.635^2-0.635^2-0.635^2) ≤ 0.5499279499 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  by
    rw [center_val h_center_raw]
    push_cast
    exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩

end
end T22.Strong.Model
