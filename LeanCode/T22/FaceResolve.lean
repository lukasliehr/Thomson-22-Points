import T22.FaceAdmissible

/-! A diagonal insertion destroys its own quadrilateral and never
creates another. Keep the original cells throughout completion. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.DrawingCounts
namespace T22.Drawing.Atlas
variable {A B T : Atlas} {x u y v i j k l : Label} {n : ℕ}

theorem Cut.old_arc (s : A.Cut x u y v) (b : (A.split x u y v).Box i k j l) : A.Arc i k j :=
  have hn : ¬ (Side x u y v i k ∨ Diagonal x y i k) :=
    fun e =>
      have ⟨_,t⟩ := s.covered e
      b.not_tri s.regular t
  have he : A.edge i k := Or.resolve_right b.a.edge fun d => hn (.inr d)
  ⟨he,(s.away he (fun e => hn (.inl e))).symm.trans b.a.next⟩

theorem Cut.old_box (s : A.Cut x u y v) (b : (A.split x u y v).Box i k j l) : A.Box i k j l :=
  ⟨s.old_arc b,s.old_arc b.rot,s.old_arc b.rot.rot,s.old_arc b.rot.rot.rot⟩

theorem Reverse.old_box (p : T.Reverse A n) (b : T.Box i k j l) : A.Box i k j l := by
  induction p with
  | start => exact b
  | erase s _ _ ih => exact s.old_box ih

theorem Reverse.parts (p : T.Reverse A n) (e : T.edge i j) :
    A.edge i j ∨ ∃ k l, A.Box i k j l := by
  induction p with
  | start => exact .inl e
  | @erase A x u y v n s _ _ ih =>
    exact ih.elim
      (fun edge => edge.elim Or.inl fun d =>
        Or.inr (d.elim (fun a => ⟨u,v,a.1.symm ▸ a.2.symm ▸ s.old⟩)
          (fun a => ⟨v,u,a.1.symm ▸ a.2.symm ▸ s.old.rot.rot⟩)))
      (fun ⟨k,l,h⟩ => .inr ⟨k,l,s.old_box h⟩)

end T22.Drawing.Atlas

open T22.Drawing
namespace T22.FaceDraw
variable {Y : Config} {B : Atlas} {n : ℕ} {i j k l : L}

theorem avoid_contact (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (s : Seed Y) (d : Degrees Y) (reg : (s.contact d).atlas.Regular)
    (cov : Cover Y) (conn : ∀ a b, Reach Y a b) (p : B.Reverse (s.contact d).atlas n)
    (e : B.edge i j) : Clean Y i j :=
  (p.parts e).elim (fun h => clean_contact ha g nc h)
    fun ⟨_,_,b⟩ =>
      have q := initial b reg
      q.clean ha g nc (q.region ha g nc s d b cov conn)

theorem legal (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (s : Seed Y) (d : Degrees Y) (reg : (s.contact d).atlas.Regular)
    (cov : Cover Y) (conn : ∀ a b, Reach Y a b) (p : B.Reverse (s.contact d).atlas n)
    (hs : B.Sphere) (sup : Supported Y B) (b : B.Box i k j l) (diag : DiagData Y i j) :
    B.Cut i k j l :=
  have q := initial (p.old_box b) reg
  have clear := q.region ha g nc s d (p.old_box b) cov conn
  ⟨hs,b,fun _ im jm => q.no_third ha g nc d clear (diag.high.floor (ha.2 _) (ha.2 _))
    (sup.floor ha _ _ im) (sup.floor ha _ _ jm)
    (avoid_contact ha g nc s d reg cov conn p im) (avoid_contact ha g nc s d reg cov conn p jm)
    (hs.ne im) (hs.ne jm)⟩

theorem resolve (ha : admissible Y) (g : Gaps Y) (nc : NoCross Y 0.475)
    (s : Seed Y) (d : Degrees Y) (reg : (s.contact d).atlas.Regular)
    (cov : Cover Y) (conn : ∀ a b, Reach Y a b) : Resolve Y (s.contact d).atlas :=
  fun _ _ p hs sup ⟨⟨_,_⟩,he⟩ =>
    have ⟨_,_,b⟩ := Atlas.mem_pending.mp he
    have q := initial (p.old_box b) reg
    have clear := q.region ha g nc s d (p.old_box b) cov conn
    (q.choose ha g nc cov clear).elim
      (fun h => ⟨_,_,_,_,legal ha g nc s d reg cov conn p hs sup b h,h⟩)
      (fun h => ⟨_,_,_,_,legal ha g nc s d reg cov conn p hs sup b.rot h,h⟩)

end T22.FaceDraw
