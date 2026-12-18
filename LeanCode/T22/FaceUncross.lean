import T22.FaceDirect

/-! Extend the disjointness proof from original contact sides to the
selected diagonals. Two diagonals of the same cell are ruled out by the
four-clique obstruction before any geometric argument. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x y z : V} {Y : Config} {i j k l m n : L}

namespace Ring4
variable (q : Ring4 Y i j k l)
include q

theorem off_side (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (out : ¬ Hull (Y i) (Y j) (Y k) (Y l) (Y m))
    (im : i ≠ m) (in' : i ≠ n) (jm : j ≠ m) (jn : j ≠ n) (h : 0 < ⟪Y m,Y n⟫) (free : Clean Y m n)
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
      linarith only [hr,mul_pos hs' h]
  have h₂ := unit_pos (ha.2 m)
  have ⟨w,hw,hn,hh⟩ := same_exit u.plus (fun e => out e.hull) (q.nonflat ha g nc) sg h₁ h₂
  have hw' := (v.swap.chain hw).swap
  hh.elim
    (fun wk => free j k jm.symm km.symm jn.symm kn.symm q.jk w (pos_path hn) hw' wk)
    (fun wk => free k i km.symm im.symm kn.symm in'.symm (back q.ik) w (pos_path hn) hw' wk)

theorem off_out (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (out : ¬ Hull (Y i) (Y j) (Y k) (Y l) (Y m))
    (im : i ≠ m) (in' : i ≠ n) (jm : j ≠ m) (jn : j ≠ n) (h : 0 < ⟪Y m,Y n⟫) (free : Clean Y m n)
    (ne : z ≠ 0) (u : Side (Y i) (Y j) z) (v : Side (Y m) (Y n) z) : False :=
  (pick_sign (t := vol (Y m) (Y i) (Y j)) (q.opposite ha g nc)).elim
    (fun sg => q.off_side ha g nc out im in' jm jn h free sg ne u v)
    (fun sg => q.right.off_side ha g nc (fun e => out e.swap) im in' jm jn h free sg ne u v)

theorem off (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (clear : Clear4 Y i j k l) (im : i ≠ m) (in' : i ≠ n) (jm : j ≠ m) (jn : j ≠ n)
    (h : 0 < ⟪Y m,Y n⟫) (free : Clean Y m n) (mn : m ≠ n)
    (avoid : ¬(m = k ∧ n = l) ∧ ¬(m = l ∧ n = k))
    (ne : z ≠ 0) (u : Side (Y i) (Y j) z) (v : Side (Y m) (Y n) z) : False :=
  if hm : m ∈ ({i,j,k,l} : Finset Label) then
    have hn : n ∉ ({i,j,k,l} : Finset Label) := fun hn =>
      by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm hn
        grind
    q.off_out ha g nc (clear n hn) in' im jn jm (h.trans_eq (real_inner_comm _ _)) free.swap ne u v.swap
  else q.off_out ha g nc (clear m hm) im in' jm jn h free ne u v

end Ring4

variable {T : Atlas} {d : Degrees Y} {s : Seed Y} {p : ℕ}

theorem uncross (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (reg : (s.contact d).atlas.Regular) (cov : Cover Y) (conn : ∀ a b, Reach Y a b)
    (path : T.Reverse (s.contact d).atlas p) (ts : T.Sphere) (pure : T.Pure)
    (st : Supported Y T)
    (im : i ≠ m) (in' : i ≠ n) (jm : j ≠ m) (jn : j ≠ n)
    (ij : T.edge i j) (mn : T.edge m n) (ne : z ≠ 0)
    (u : Side (Y i) (Y j) z) (v : Side (Y m) (Y n) z) : False :=
  have clean := avoid_contact ha g nc s d reg cov conn path mn
  (path.parts ij).elim
    (fun e => clean _ _ im.symm jm.symm in'.symm jn.symm e z ne v u)
    fun ⟨k,l,b⟩ =>
      have bad : ¬ T.edge k l := no_four ts pure ij (path.mono b.a.edge) (ts.rev (path.mono b.d.edge))
        (ts.rev (path.mono b.b.edge)) (path.mono b.c.edge)
      have q := initial b reg
      have hx := q.region ha g nc s d b cov conn
      q.off ha g nc hx im in' jm jn (lt_of_lt_of_le (by norm_num) (st.floor ha _ _ mn))
        clean (ts.ne mn) ⟨fun e => bad (e.1 ▸ e.2 ▸ mn),fun e => bad (e.1 ▸ e.2 ▸ ts.rev mn)⟩ ne u v

end T22.FaceDraw
