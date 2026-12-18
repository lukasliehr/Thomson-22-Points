import T22.FaceOrient

/-! A positive-height diagonal in the original contact square. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x : V} {Y : Config} {i j k l m : L}

def Clear4 (Y : Config) (i j k l : L) : Prop :=
  ∀ m ∉ ({i,j,k,l} : Finset Label), ¬Hull (Y i) (Y j) (Y k) (Y l) (Y m)

theorem Clear4.rot (h : Clear4 Y i j k l) : Clear4 Y k l j i :=
  fun m hm he => h m (by simpa [or_assoc,or_left_comm,or_comm] using hm) he.rot.rot.rot

theorem Clear4.swap (h : Clear4 Y i j k l) : Clear4 Y i j l k :=
  fun m hm he => h m (by simpa [or_assoc,or_left_comm,or_comm] using hm) he.swap

theorem Clear4.left (h : Clear4 Y i j k l) : Clear4 Y j i k l := h.rot.rot.swap

theorem selected {a b c d : V} {p q r t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (ht : 0 < t) (le : p+q ≤ r+t) (e : p • a+q • b = r • c+t • d) :
    Nonempty (Center.Outer a b c d) :=
  have hs := add_pos hp hq
  have hu := add_pos hr ht
  ⟨⟨p/(p+q),r/(r+t),(p+q)/(r+t),div_pos hr hu,
    (div_lt_one hu).mpr (lt_add_of_pos_right _ ht),(div_le_one hu).mpr le,
    by
      have h := congrArg (fun x => (r+t)⁻¹ • x) e
      simp only [smul_add,smul_smul] at h ⊢
      rw [show (p+q)/(r+t)*(p/(p+q)) = (r+t)⁻¹*p by field_simp,
        show (p+q)/(r+t)*(1-p/(p+q)) = (r+t)⁻¹*q by field_simp; ring,
        show r/(r+t) = (r+t)⁻¹*r by field_simp,
        show 1-(r+t)⁻¹*r = (r+t)⁻¹*t by field_simp; ring]
      exact h⟩⟩

namespace Ring4
variable (q : Ring4 Y i j k l)
include q

theorem region (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (s : Seed Y) (d : Degrees Y) (h : (s.contact d).atlas.Box i k j l)
    (cov : Cover Y) (conn : ∀ a b, Reach Y a b) : Clear4 Y i j k l :=
  have o₁ := q.towards ha g nc s d h cov conn
  have o₂ := q.rot.rot.towards ha g nc s d h.rot.rot cov conn
  have ⟨_,_,_,a,b,c,e⟩ := q.cross ha g nc
  fun m hm inn =>
    have im : i ≠ m := fun t => hm (by simp [t])
    have jm : j ≠ m := fun t => hm (by simp [t])
    have km : k ≠ m := fun t => hm (by simp [t])
    have lm : l ≠ m := fun t => hm (by simp [t])
    (inn.triangles a b c e).elim
      (q.no_inside ha g s ((s.next d _ _ q.ik).symm.trans h.a.next) o₁ im jm km)
      fun ⟨r,t,u,hr,ht,hu,he⟩ =>
        q.rot.rot.no_inside ha g s ((s.next d _ _ q.rot.rot.ik).symm.trans h.c.next)
          o₂ jm im lm ⟨t,r,u,ht,hr,hu,he.trans (by rw [add_comm (r • Y i)])⟩

theorem plane (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475) (cov : Cover Y)
    (clear : Clear4 Y i j k l) (o : Center.Outer (Y i) (Y j) (Y k) (Y l)) :
    DiagData Y i j :=
  have ⟨u⟩ := center_exists (q.nonflat ha g nc)
  have ⟨v⟩ := center_exists (q.right.nonflat ha g nc)
  have us := o.support u
  have vs := o.swap.support v
  let f : Cell Y {i,j,k,l} i j k :=
    ⟨u,fun r s t hr hs ht _ he =>
      q.boundary ha g nc clear (center_mem u r s t hr hs ht he).hull u.unit⟩
  let b : Cell Y {i,j,k,l} i j l :=
    ⟨v,fun r s t hr hs ht _ he =>
      q.boundary ha g nc clear (center_mem v r s t hr hs ht he).hull.swap v.unit⟩
  have ui : u.Inside := f.inside ha g cov fun z hz =>
    by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> first | exact u.ha.le | exact u.hb.le | exact u.hc.le | exact us
  have vi : v.Inside := b.inside ha g cov fun z hz =>
    by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> first | exact v.ha.le | exact v.hb.le | exact v.hc.le | exact vs
  have ⟨uh,vh⟩ := o.heights u v (ha.2 i) (ha.2 j) (ha.2 k) (ha.2 l)
    (g.cap _ _ q.ne).le (g.cap _ _ (adj_ne q.ik)).le (g.cap _ _ (adj_ne q.jk)).le
    (g.cap _ _ (adj_ne q.il)).le (g.cap _ _ (adj_ne q.jl)).le
    (adj_bound q.ik) (adj_bound q.jk) (adj_bound q.il) (adj_bound q.jl) ui vi
  ⟨k,l,q.ne',q.ik,q.jk,q.il,q.jl,⟨u.n,u.d,u.unit,uh,u.ha,u.hb,u.hc,us⟩,
    ⟨v.n,v.d,v.unit,vh,v.ha,v.hb,v.hc,vs⟩⟩

theorem choose (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475) (cov : Cover Y)
    (clear : Clear4 Y i j k l) : DiagData Y i j ∨ DiagData Y k l :=
  have ⟨r,s,t,hr,hs,ht,e⟩ := q.cross ha g nc
  (le_total (r+s) (t+1)).elim
    (fun le => Or.inl (q.plane ha g nc cov clear (Classical.choice
      (selected hr hs ht zero_lt_one le (by rw [one_smul,e])))))
    (fun le => Or.inr (q.flip.plane ha g nc cov clear.rot.swap (Classical.choice
      (selected ht zero_lt_one hr hs le (by rw [one_smul,e])))))

end Ring4
end T22.FaceDraw
