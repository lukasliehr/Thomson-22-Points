import T22.FaceReach

/-! Every quadrangular face must bound its small spherical region. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {Y : Config} {i j k l m n : L}

theorem Seed.next (s : Seed Y) (d : Degrees Y) (i j : L) (h : Adj Y i j) :
    (s.contact d).atlas.turn i j = s.follow j i (back h) := by
  obtain ⟨a,ha,hb⟩ := head_surj h
  exact
    have ht : (s.contact d).atlas.turn (head a) (head (rev a)) =
        head (rev (s.step a)) := (s.contact d).recover a
    by rw [ha,hb] at ht; exact ht.trans (s.read ha hb _)

theorem initial {s : Seed Y} {d : Degrees Y} (h : (s.contact d).atlas.Box i k j l)
    (reg : (s.contact d).atlas.Regular) : Ring4 Y i j k l :=
  have hh := h.dist reg
  ⟨hh.2.1,hh.2.2.2.2.1,h.a.edge,back h.d.edge,back h.b.edge,h.c.edge,h.diag reg,h.rot.diag reg⟩

namespace Ring4
variable (q : Ring4 Y i j k l)
include q

theorem steps (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (s : Seed Y) (d : Degrees Y) (h : (s.contact d).atlas.Box i k j l)
    (ori : vol (Y k) (Y j) (Y i) < 0) (e : Adj Y m n)
    (inM : Hull (Y i) (Y j) (Y k) (Y l) (Y m)) :
    Hull (Y i) (Y j) (Y k) (Y l) (Y n) :=
  Classical.byContradiction fun out =>
    have notI : i ≠ n := fun eq => out (eq ▸ Hull.corner (Y i) (Y j) (Y k) (Y l))
    have notJ : j ≠ n := fun eq => out (eq ▸ (Hull.corner (Y j) (Y i) (Y l) (Y k)).rot.rot)
    have notK : k ≠ n := fun eq => out (eq ▸ (Hull.corner (Y k) (Y l) (Y j) (Y i)).rot.rot.rot)
    have notL : l ≠ n := fun eq => out (eq ▸ (Hull.corner (Y l) (Y k) (Y i) (Y j)).rot)
    have o₂ := q.sign ha g nc ori
    have o₃ := q.rot.sign ha g nc o₂
    have o₄ := q.rot.rot.sign ha g nc o₃
    have badK : ¬ Adj Y k n := fun a => out (q.enter ha g nc s
      ((s.next d i k q.ik).symm.trans h.a.next) ori a notI notJ notL)
    have badJ : ¬ Adj Y j n := fun a => out ((q.rot.enter ha g nc s
      ((s.next d _ _ q.rot.ik).symm.trans h.b.next) o₂ a notK notL notI).rot.rot.rot)
    have badL : ¬ Adj Y l n := fun a => out ((q.rot.rot.enter ha g nc s
      ((s.next d _ _ q.rot.rot.ik).symm.trans h.c.next) o₃ a notJ notI notK).rot.rot)
    have badI : ¬ Adj Y i n := fun a => out ((q.rot.rot.rot.enter ha g nc s
      ((s.next d _ _ q.rot.rot.rot.ik).symm.trans h.d.next) o₄ a notL notK notJ).rot)
    have bad (a b : L) (f : Adj Y a b) (na : ¬Adj Y a n) (nb : ¬Adj Y b n)
        (an : a ≠ n) (bn : b ≠ n) (z : V) (hz : Side (Y m) (Y n) z) (ne : z ≠ 0)
        (u : Side (Y a) (Y b) z) : False :=
      disjoint ha g nc ⟨f,e,fun t => na (t.symm ▸ e),an,fun t => nb (t.symm ▸ e),bn⟩ z ne u hz
    have ⟨z,hz,ne,br⟩ := q.leave ha g nc inM out (unit_pos (ha.2 m))
      (lt_of_lt_of_le (by norm_num) (adj_bound e))
    br.elim (bad i k q.ik badI badK notI notK z hz ne)
      (fun u => u.elim (bad i l q.il badI badL notI notL z hz ne)
        (fun v => v.elim (bad j k q.jk badJ badK notJ notK z hz ne)
          (bad j l q.jl badJ badL notJ notL z hz ne)))

theorem towards (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (s : Seed Y) (d : Degrees Y) (h : (s.contact d).atlas.Box i k j l)
    (cov : Cover Y) (conn : ∀ a b, Reach Y a b) :
    0 < vol (Y k) (Y j) (Y i) :=
  have ne : vol (Y k) (Y j) (Y i) ≠ 0 :=
    (vol_cycle _ _ _).trans_ne (q.left.nonflat ha g nc)
  ne.lt_or_gt.resolve_left fun neg =>
    have ⟨n,hn⟩ := q.exterior ha cov
    have reach := conn i n
    have inside (x : Label) (hr : Reach Y i x) : Hull (Y i) (Y j) (Y k) (Y l) (Y x) :=
      by
        induction hr with
        | refl => exact Hull.corner _ _ _ _
        | tail _ he ih => exact q.steps ha g nc s d h neg he ih
    hn (inside n reach)

end Ring4
end T22.FaceDraw
