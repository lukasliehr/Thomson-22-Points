import T22.FaceContactCells
import Mathlib.Tactic.LinearCombination

/-!
# Projected contact quadrilaterals

Two nonadjacent opposite pairs and four contact sides place the four
directions in a common hemisphere. If one corner is in the positive
cone of the others, its opposite corner is a contact, a contradiction.
Signs in a linear dependence then force an intersection of the diagonals.
-/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x y z : V} {Y : Config} {i j k l : L}

theorem contact_cone (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hx : ‖x‖ = 1)
    (ab : 0.475 ≤ ⟪a,b⟫) (ac : 0.475 ≤ ⟪a,c⟫) (h : Cone b c a x) :
    0.475 ≤ ⟪a,x⟫ :=
  have ⟨r,s,t,hr,hs,ht,e⟩ := h
  have h₁ : 1 ≤ r+s+t :=
    calc
      _ = ‖r • b+s • c+t • a‖ := hx.symm.trans (congrArg _ e)
      _ ≤ ‖r • b‖ + ‖s • c‖ + ‖t • a‖ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = _ := by simp [norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs,
        Real.norm_of_nonneg ht,ha,hb,hc]
  have h₂ := congrArg (fun u => ⟪a,u⟫) e
  by
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha] at h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ab hr,mul_le_mul_of_nonneg_left ac hs,ht]

structure Ring4 (Y : Config) (i j k l : L) : Prop where
  ne : i ≠ j
  ne' : k ≠ l
  ik : Adj Y i k
  il : Adj Y i l
  jk : Adj Y j k
  jl : Adj Y j l
  ij : ¬Adj Y i j
  kl : ¬Adj Y k l

namespace Ring4
variable (q : Ring4 Y i j k l)
include q

theorem left : Ring4 Y j i k l := ⟨q.ne.symm,q.ne',q.jk,q.jl,q.ik,q.il,fun e => q.ij (back e),q.kl⟩
theorem right : Ring4 Y i j l k := ⟨q.ne,q.ne'.symm,q.il,q.ik,q.jl,q.jk,q.ij,fun e => q.kl (back e)⟩
theorem flip : Ring4 Y k l i j := ⟨q.ne',q.ne,back q.ik,back q.jk,back q.il,back q.jl,q.kl,q.ij⟩

theorem diagonal : ⟪Y i,Y j⟫ < 0.475 :=
  lt_of_not_ge fun e => q.ij (mem_neighbors.mpr ⟨q.ne.symm,e⟩)

theorem lone (ha : admissible Y) {r s t u : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hp : 0 < r+s+t+u)
    (e : r • Y i = s • Y j + t • Y k + u • Y l) : False :=
  have h₁ : r ≤ s+t+u :=
    calc
      _ = ‖r • Y i‖ := by rw [norm_smul,Real.norm_of_nonneg hr,ha.2,mul_one]
      _ = _ := congrArg _ e
      _ ≤ ‖s • Y j‖ + ‖t • Y k‖ + ‖u • Y l‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = _ := by simp [norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg ht,
        Real.norm_of_nonneg hu,ha.2]
  have he := congrArg (fun z => ⟪Y j,z⟫) e
  have h₂ : 0.475*(s+t+u) ≤ r * ⟪Y j,Y i⟫ := by
    simp only [real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,ha.2] at he
    linarith only [he,mul_le_mul_of_nonneg_left (adj_bound q.jk) ht,
      mul_le_mul_of_nonneg_left (adj_bound q.jl) hu,hs]
  have h₃ : 0 < r := lt_of_le_of_ne hr fun e => by rw [← e] at h₂; linarith
  by linarith only [h₁,h₂,mul_lt_mul_of_pos_left q.left.diagonal h₃]

theorem forbidden (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    {r s t u : ℝ} (hr : 0 < r) (hs : s ≤ 0)
    (e : r • Y i + s • Y j + t • Y k + u • Y l = 0) : False :=
  have h : Two Y i k j l := ⟨q.ik,q.jl,q.ne,adj_ne q.il,(adj_ne q.jk).symm,q.ne'⟩
  have h' : Two Y i l j k := ⟨q.il,q.jk,q.ne,adj_ne q.ik,(adj_ne q.jl).symm,q.ne'.symm⟩
  (le_total 0 t).elim
    (fun ht => (le_total 0 u).elim
      (fun hu => q.left.lone ha (neg_nonneg.mpr hs) hr.le ht hu (by linarith)
        (by linear_combination (norm := module) -e))
      (fun hu => two_apart ha g nc h r t (-s) (-u) hr.le ht (neg_nonneg.mpr hs)
        (neg_nonneg.mpr hu) (by linarith) (by linear_combination (norm := module) e)))
    (fun ht => (le_total 0 u).elim
      (fun hu => two_apart ha g nc h' r u (-s) (-t) hr.le hu (neg_nonneg.mpr hs)
        (neg_nonneg.mpr ht) (by linarith) (by linear_combination (norm := module) e))
      (fun hu => q.lone ha hr.le (neg_nonneg.mpr hs) (neg_nonneg.mpr ht) (neg_nonneg.mpr hu)
        (by linarith) (by linear_combination (norm := module) e)))

theorem hemisphere (ha : admissible Y) :
    0 < 1+⟪Y i,Y j⟫ :=
  have h := norm_add_sq_real (Y i) (Y j)
  have hp : 0 < ‖Y i + Y j‖ := norm_pos_iff.mpr fun he =>
    have hx := congrArg (fun x => ⟪x,Y k⟫) he
    by
      simp only [inner_add_left,inner_zero_left] at hx
      linarith only [hx,adj_bound q.ik,adj_bound q.jk]
  by linarith only [h,congrArg (·^2) (ha.2 i),congrArg (·^2) (ha.2 j),sq_pos_of_pos hp]

theorem nonflat (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475) :
    vol (Y i) (Y j) (Y k) ≠ 0 :=
  let w := Face.vec (Y i) (Y j)
  have hp : 0 < vol w (Y i) (Y j) :=
    have eq : vol w (Y i) (Y j) = ⟪Y i,Y i⟫*⟪Y j,Y j⟫-⟪Y i,Y j⟫^2 :=
      by simp only [vol,Face.inner_xyz,w,Face.vec]; simp; ring
    by
      rw [eq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,ha.2,ha.2]
      linarith only [mul_pos (q.hemisphere ha) (show 0 < 1-⟪Y i,Y j⟫ by linarith only [q.diagonal])]
  fun he =>
    have e := dual (Y i) (Y j) (Y k) w
    have eq : vol w (Y i) (Y j) • Y k + (0:ℝ) • Y l + vol w (Y j) (Y k) • Y i +
        vol w (Y k) (Y i) • Y j = 0 := by
      rw [he,zero_smul] at e
      linear_combination (norm := module) -e
    q.flip.forbidden ha g nc hp le_rfl eq

theorem cross (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475) :
    ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧
      r • Y i + s • Y j = t • Y k + Y l :=
  have ⟨r,s,u,he⟩ := span (q.nonflat ha g nc) (Y l)
  have hu : 0 < -u := lt_of_not_ge fun h =>
    q.flip.left.forbidden ha g nc (by norm_num : (0:ℝ) < 1) h
      (t := -r) (u := -s) (by linear_combination (norm := module) he)
  have eq : r • Y i + s • Y j = -u • Y k + Y l :=
    by linear_combination (norm := module) -he
  have extra : 0 < r ∨ 0 < s := or_iff_not_imp_left.mpr fun hr =>
    lt_of_not_ge fun hs =>
      have a : ⟪Y i+Y j,Y i⟫ = 1+⟪Y i,Y j⟫ := by
        rw [inner_add_left,real_inner_self_eq_norm_sq,ha.2,one_pow,real_inner_comm (Y i) (Y j)]
      have b : ⟪Y i+Y j,Y j⟫ = 1+⟪Y i,Y j⟫ := by
        rw [inner_add_left,real_inner_self_eq_norm_sq,ha.2,one_pow,add_comm]
      have hk : 0 < ⟪Y i+Y j,Y k⟫ := by rw [inner_add_left]; linarith only [adj_bound q.ik,adj_bound q.jk]
      have hl : 0 < ⟪Y i+Y j,Y l⟫ := by rw [inner_add_left]; linarith only [adj_bound q.il,adj_bound q.jl]
      have hx := congrArg (fun x => ⟪Y i+Y j,x⟫) eq
      by
        simp only [inner_add_right,real_inner_smul_right] at hx
        linarith only [hx,mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) ((q.hemisphere ha).trans_eq a.symm).le,mul_nonpos_of_nonpos_of_nonneg hs ((q.hemisphere ha).trans_eq b.symm).le,mul_pos hu hk,hl]
  have hr : 0 < r := extra.elim id fun hs => lt_of_not_ge fun h =>
    q.left.forbidden ha g nc hs h (t := u) (u := -1) (by linear_combination (norm := module) -he)
  have hs : 0 < s := lt_of_not_ge fun h =>
    q.forbidden ha g nc hr h (t := u) (u := -1) (by linear_combination (norm := module) -he)
  ⟨r,s,-u,hr,hs,hu,eq⟩

theorem opposite (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475) :
    vol (Y k) (Y i) (Y j) * vol (Y l) (Y i) (Y j) < 0 :=
  have ⟨r,s,t,_,_,ht,e⟩ := q.cross ha g nc
  have he : t*vol (Y k) (Y i) (Y j) + vol (Y l) (Y i) (Y j) = 0 := by
    have hx := congrArg (fun v => vol v (Y i) (Y j)) e
    simp [vol] at hx ⊢
    linarith only [hx]
  have ne : vol (Y k) (Y i) (Y j) ≠ 0 :=
    (vol_cycle _ _ _).trans_ne (q.nonflat ha g nc)
  by linarith only [congrArg (· * vol (Y k) (Y i) (Y j)) he,mul_pos ht (sq_pos_of_ne_zero ne)]

end Ring4
end T22.FaceDraw
