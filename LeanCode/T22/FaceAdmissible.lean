import T22.FaceThin

/-! The selected diagonal is legal. A third common neighbor must either
be on the small side of a quadrilateral, meet an existing side, or form
a separating three-cycle containing one of the corners. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts Finset
namespace T22.FaceDraw
variable {Y : Config} {i j k l m n : L}

theorem avoids_side {r s t : ℝ} (ha : admissible Y) (ik : Adj Y i k) (jm : Clean Y j m)
    (ij : i ≠ j) (jk : j ≠ k) (im : i ≠ m) (km : k ≠ m)
    (pos : 0 < ⟪Y j,Y m⟫) (hr : 0 ≤ r) (hs : s ≤ 0) (ht : 0 ≤ t)
    (e : Y m = r • Y i + s • Y j + t • Y k) : False :=
  let z := -s • Y j + Y m
  have h₁ : Side (Y j) (Y m) z := ⟨-s,1,neg_nonneg.mpr hs,zero_le_one,by rw [one_smul]⟩
  have h₂ : Side (Y i) (Y k) z :=
    ⟨r,t,hr,ht, by rw [show z = -s • Y j + Y m from rfl,e]; module⟩
  have nz : 0 < ⟪Y j,z⟫ :=
    by rw [show z = -s • Y j + Y m from rfl,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha.2]
       linarith only [hs,pos]
  jm i k ij.symm jk im.symm km.symm ik z (pos_path nz) h₁ h₂

namespace Ring4
variable (q : Ring4 Y i j k l)
include q

theorem no_third_side (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (hd : Degrees Y) (clear : Clear4 Y i j k l)
    (ij : 0.334978 ≤ ⟪Y i,Y j⟫) (im : 0.334978 ≤ ⟪Y i,Y m⟫) (jm : 0.334978 ≤ ⟪Y j,Y m⟫)
    (a : Clean Y i m) (b : Clean Y j m) (hi : i ≠ m) (hj : j ≠ m) (hk : k ≠ m) (hl : l ≠ m)
    (sg : 0 ≤ vol (Y m) (Y i) (Y j) * vol (Y k) (Y i) (Y j)) : False :=
  have ⟨r,s,t,e⟩ := span (q.nonflat ha g nc) (Y m)
  have he : vol (Y m) (Y i) (Y j) = t*vol (Y k) (Y i) (Y j) :=
    by rw [e]; simp [vol]; ring
  have ne : vol (Y k) (Y i) (Y j) ≠ 0 := (vol_cycle _ _ _).trans_ne (q.nonflat ha g nc)
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_left
    (by linarith only [sg,congrArg (· * vol (Y k) (Y i) (Y j)) he]) (sq_pos_of_ne_zero ne)
  if hr : 0 ≤ r then
    if hs : 0 ≤ s then clear m (by grind) (Cone.hull ⟨r,s,t,hr,hs,ht,e⟩)
    else avoids_side ha q.ik b q.ne (adj_ne q.jk) hi hk (lt_of_lt_of_le (by norm_num) jm)
      hr (le_of_not_ge hs) ht e
  else if hs : 0 ≤ s then
    avoids_side ha q.jk a q.ne.symm (adj_ne q.ik) hj hk (lt_of_lt_of_le (by norm_num) im)
      hs (le_of_not_ge hr) ht (e.trans (by rw [add_comm (r • Y i)]))
  else
    have ht' : 0 < t := lt_of_le_of_ne ht fun eq =>
      have hx := congrArg (fun v => ⟪Y i,v⟫) e
      have hs' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs)
        (le_trans (by norm_num : (0:ℝ) ≤ 0.334978) ij)
      by
        simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha.2,← eq] at hx
        linarith only [hx,hs',im,lt_of_not_ge hr]
    have cross : vol (Y i) (Y j) (Y m) ≠ 0 :=
      (vol_cycle _ _ _).symm.trans_ne (he.trans_ne (mul_ne_zero ht'.ne' ne))
    have re : t • Y k = (-r) • Y i + (-s) • Y j + Y m :=
      by rw [e]; module
    have bad : Cone (Y i) (Y j) (Y m) (Y k) :=
      ⟨t⁻¹*(-r),t⁻¹*(-s),t⁻¹,
       mul_nonneg (inv_pos.mpr ht').le (neg_nonneg.mpr (le_of_not_ge hr)),
       mul_nonneg (inv_pos.mpr ht').le (neg_nonneg.mpr (le_of_not_ge hs)),(inv_pos.mpr ht').le,
       by rw [mul_smul,mul_smul,← smul_add,← smul_add,← re,inv_smul_smul₀ ht'.ne']⟩
    empty_cycle ha g hd ij im jm (q.clean ha g nc clear) a b cross
      (by have := adj_ne q.ik; have := adj_ne q.jk; grind) bad

theorem no_third (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (hd : Degrees Y) (clear : Clear4 Y i j k l)
    (ij : 0.334978 ≤ ⟪Y i,Y j⟫) (im : 0.334978 ≤ ⟪Y i,Y m⟫) (jm : 0.334978 ≤ ⟪Y j,Y m⟫)
    (a : Clean Y i m) (b : Clean Y j m) (hi : i ≠ m) (hj : j ≠ m) :
    m = k ∨ m = l :=
  Classical.byContradiction fun hn =>
    have hk : k ≠ m := fun eq => hn (.inl eq.symm)
    have hl : l ≠ m := fun eq => hn (.inr eq.symm)
    (pick_sign (t := vol (Y m) (Y i) (Y j)) (q.opposite ha g nc)).elim
      (q.no_third_side ha g nc hd clear ij im jm a b hi hj hk hl)
      (q.right.no_third_side ha g nc hd clear.swap ij im jm a b hi hj hl hk)

end Ring4
end T22.FaceDraw
