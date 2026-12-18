import T22.FaceSectorOrder

/-! The exterior cannot be the facial side. Otherwise no contact path
from the four corners reaches a particle in the opposite hemisphere. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x : V} {Y : Config} {i j k l m n : L}

theorem disjoint (hy : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (h : Two Y i j k l) (z : V) (ne : z ≠ 0) (u : Side (Y i) (Y j) z)
    (v : Side (Y k) (Y l) z) : False :=
  have ⟨r,s,hr,hs,hp,he⟩ := u.strict ne
  have ⟨p,q,h₁,h₂,hq,hf⟩ := v.strict ne
  two_apart hy g nc h r s p q hr hs h₁ h₂ (by linarith)
    (by linear_combination (norm := module) hf - he)

namespace Ring4
variable (q : Ring4 Y i j k l)
include q

theorem rot : Ring4 Y k l j i := q.flip.right

theorem sign (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (ori : vol (Y k) (Y j) (Y i) < 0) : vol (Y j) (Y l) (Y k) < 0 :=
  have ⟨r,s,t,hr,_,_,e⟩ := q.cross ha g nc
  have he : vol (Y j) (Y l) (Y k) = r * vol (Y k) (Y j) (Y i) := by
    rw [show Y l = r • Y i + s • Y j - t • Y k by rw [e,add_comm,add_sub_cancel_right]]
    simp [vol]
    ring
  he.trans_lt (mul_neg_of_pos_of_neg hr ori)

theorem enter (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (s : Seed Y) (h : s.follow k i (back q.ik) = j) (ori : vol (Y k) (Y j) (Y i) < 0)
    (a : Adj Y k m) (im : i ≠ m) (jm : j ≠ m) (lm : l ≠ m) :
    Hull (Y i) (Y j) (Y k) (Y l) (Y m) :=
  have ⟨r,t,u,he⟩ := span (q.nonflat ha g nc) (Y m)
  have ⟨u₁,u₂⟩ := tangent he
  have f := s.sector (back q.ik) (back q.jk) a q.ne im jm h
  have no := s.neg_of_real ori (adj_ne (back q.jk)) (adj_ne (back q.ik)) q.ne.symm
  have hr : 0 ≤ r := le_of_not_gt fun lt =>
    no (f.1 (s.orient_of_real ((mul_pos_of_neg_of_neg lt ori).trans_eq u₁.symm))).1
  have ht : 0 ≤ t := le_of_not_gt fun lt =>
    no (f.2 (s.orient_of_real ((mul_pos_of_neg_of_neg lt ori).trans_eq u₂.symm))).2
  if hu : 0 ≤ u then Cone.hull ⟨r,t,u,hr,ht,hu,he⟩
  else
    let v : V := Y m - u • Y k
    have ev : v = r • Y i + t • Y j := by rw [show v = Y m - u • Y k from rfl,he,add_sub_cancel_right]
    have sg : 0 ≤ vol (Y m) (Y i) (Y j) * vol (Y l) (Y i) (Y j) :=
      have e : vol (Y m) (Y i) (Y j) = u*vol (Y k) (Y i) (Y j) :=
        by rw [he]; simp [vol]; ring
      by rw [e,mul_assoc]; exact (mul_pos_of_neg_of_neg (lt_of_not_ge hu) (q.opposite ha g nc)).le
    have hxx : 0 < ⟪Y k,v⟫ :=
      by rw [show v = Y m - u • Y k from rfl,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha.2]
         linarith only [adj_bound a,lt_of_not_ge hu]
    have hxy : 0 < ⟪Y k,Y m⟫ := lt_of_lt_of_le (by norm_num) (adj_bound a)
    have ab : Side (Y i) (Y j) v := ⟨r,t,hr,ht,ev⟩
    have vk : Side (Y k) (Y m) v := ⟨-u,1,(neg_pos.mpr (lt_of_not_ge hu)).le,zero_le_one,
      by rw [show v = Y m - u • Y k from rfl,neg_smul,one_smul,sub_eq_add_neg,add_comm]⟩
    Classical.byContradiction fun out =>
      have ht : ¬Cone (Y i) (Y j) (Y l) (Y m) := fun h => out h.hull.swap
      have ⟨z,hz,hp,u⟩ := same_exit ab.plus ht (q.right.nonflat ha g nc) sg hxx hxy
      u.elim
        (fun h => disjoint ha g nc ⟨a,q.jl,(adj_ne q.jk).symm,q.ne',jm.symm,lm.symm⟩ z
          (pos_path hp) (vk.chain hz) h)
        (fun h => disjoint ha g nc ⟨a,q.il,(adj_ne q.ik).symm,q.ne',im.symm,lm.symm⟩ z
          (pos_path hp) (vk.chain hz) h.swap)

end Ring4
end T22.FaceDraw
