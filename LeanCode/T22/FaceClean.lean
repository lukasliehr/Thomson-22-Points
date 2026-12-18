import T22.FaceCap

/-! A diagonal of an empty quadrilateral cannot meet a disjoint contact.
A line through the alleged intersection leaves the quadrilateral at a
contact on the same side as the exterior endpoint. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x y z : V} {Y : Config} {i j k l m n : L}

def Clean (Y : Config) (i j : L) : Prop :=
  ∀ m n, i ≠ m → i ≠ n → j ≠ m → j ≠ n → Adj Y m n →
    ∀ z, z ≠ 0 → Side (Y i) (Y j) z → Side (Y m) (Y n) z → False

theorem Clean.swap (h : Clean Y i j) : Clean Y j i :=
  fun m n jm jn im in' a z ne u v => h m n im in' jm jn a z ne u.swap v

theorem clean_contact (hy : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (h : Adj Y i j) : Clean Y i j :=
  fun _ _ im in' jm jn a => disjoint hy g nc ⟨h,a,im,in',jm,jn⟩

theorem Side.scaled (h : Side a b x) {r : ℝ} (hr : 0 ≤ r) : Side a b (r • x) :=
  have ⟨u,v,hu,hv,e⟩ := h
  ⟨r*u,r*v,mul_nonneg hr hu,mul_nonneg hr hv,by rw [e,smul_add,smul_smul,smul_smul]⟩

theorem Side.zeroVol (h : Side a b z) : vol z a b = 0 :=
  have ⟨r,s,_,_,e⟩ := h
  by rw [e]; simp [vol]; ring

theorem vol_add (a b x y : V) (r s : ℝ) :
    vol (r • x + s • y) a b = r * vol x a b + s * vol y a b :=
  by simp [vol]; ring

theorem pick_sign {u v t : ℝ} (h : u*v < 0) : 0 ≤ t*u ∨ 0 ≤ t*v :=
  or_iff_not_imp_left.mpr fun e => le_of_not_gt fun w =>
    have hn := mul_pos_of_neg_of_neg (lt_of_not_ge e) w
    by linarith only [hn,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h.le]

namespace Ring4
variable (q : Ring4 Y i j k l)
include q

theorem clean_side (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (out : ¬ Hull (Y i) (Y j) (Y k) (Y l) (Y m))
    (im : i ≠ m) (in' : i ≠ n) (jm : j ≠ m) (jn : j ≠ n) (h : Adj Y m n)
    (sg : 0 ≤ vol (Y m) (Y i) (Y j) * vol (Y k) (Y i) (Y j))
    (ne : z ≠ 0) (u : Side (Y i) (Y j) z) (v : Side (Y m) (Y n) z) : False :=
  have ⟨r,s,hr,hs,hp,e⟩ := v.strict ne
  have km : k ≠ m := fun t => out (t ▸ (Hull.corner (Y k) (Y l) (Y j) (Y i)).rot.rot.rot)
  have hs' : 0 < s := lt_of_le_of_ne hs fun t =>
    have hr' : 0 < r := by linarith
    have eq : r⁻¹ • z = Y m :=
      by rw [e,← t,zero_smul,add_zero,inv_smul_smul₀ hr'.ne']
    out (eq ▸ ((u.scaled (inv_pos.mpr hr').le).plus.hull))
  have kn : k ≠ n := fun t =>
    have eq : r * vol (Y m) (Y i) (Y j) + s * vol (Y k) (Y i) (Y j) = 0 :=
      by rw [← vol_add, t,← e]; exact u.zeroVol
    have hv := left_ne_zero_of_mul (q.opposite ha g nc).ne
    by linarith only [congrArg (· * vol (Y k) (Y i) (Y j)) eq,
      mul_nonneg hr sg,mul_pos hs' (sq_pos_of_ne_zero hv)]
  have h₁ : 0 < ⟪Y m,z⟫ :=
    by
      rw [e,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha.2]
      linarith only [hr,mul_pos hs' (show 0 < ⟪Y m,Y n⟫ by linarith only [adj_bound h])]
  have h₂ := unit_pos (ha.2 m)
  have ⟨w,hw,hn,hh⟩ := same_exit u.plus (fun e => out e.hull) (q.nonflat ha g nc) sg h₁ h₂
  have hw' := (v.swap.chain hw).swap
  hh.elim
    (fun wk => disjoint ha g nc ⟨h,q.jk,jm.symm,km.symm,jn.symm,kn.symm⟩ w (pos_path hn) hw' wk)
    (fun wk => disjoint ha g nc ⟨h,back q.ik,km.symm,im.symm,kn.symm,in'.symm⟩ w (pos_path hn) hw' wk)

theorem clean_out (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (out : ¬ Hull (Y i) (Y j) (Y k) (Y l) (Y m))
    (im : i ≠ m) (in' : i ≠ n) (jm : j ≠ m) (jn : j ≠ n) (h : Adj Y m n)
    (ne : z ≠ 0) (u : Side (Y i) (Y j) z) (v : Side (Y m) (Y n) z) : False :=
  (pick_sign (t := vol (Y m) (Y i) (Y j)) (q.opposite ha g nc)).elim
    (fun sg => q.clean_side ha g nc out im in' jm jn h sg ne u v)
    (fun sg => q.right.clean_side ha g nc (fun e => out e.swap) im in' jm jn h sg ne u v)

theorem clean (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (clear : Clear4 Y i j k l) : Clean Y i j :=
  fun m n im in' jm jn h z ne u v =>
    if hm : m ∈ ({i,j,k,l} : Finset Label) then
      have hn : n ∉ ({i,j,k,l} : Finset Label) := fun hn =>
        have nm := adj_ne h
        have kl := q.kl
        have lk := q.flip.left.ij
        by
          simp only [Finset.mem_insert,Finset.mem_singleton] at hm hn
          grind
      q.clean_out ha g nc (clear n hn) in' im jn jm (back h) ne u v.swap
    else q.clean_out ha g nc (clear m hm) im in' jm jn h ne u v

end Ring4
end T22.FaceDraw
