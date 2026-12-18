import T22.FaceMapThree

/- Adapted for the contact graph of 22 points from the corresponding T17 map proofs. -/

/-! A16. A spherical map with a successor at each directed edge.
    The integer labels stay fixed as quadrilaterals are triangulated. -/

noncomputable section
open Finset T22.DrawingCounts
open scoped Classical

namespace T22.Drawing

structure Atlas where
  edge : Label → Label → Prop
  turn : Label → Label → Label

namespace Atlas
variable {A : Atlas} {x u y v z a b : Label}

def nbr (A : Atlas) (x : Label) := univ.filter (A.edge x)

@[simp] theorem mem_nbr : u ∈ A.nbr x ↔ A.edge x u := by simp [nbr]

structure Arc (A : Atlas) (x u y : Label) : Prop where
  edge : A.edge x u
  next : A.turn x u = y

structure Tri (A : Atlas) (x u y : Label) : Prop where
  a : A.Arc x u y
  b : A.Arc u y x
  c : A.Arc y x u

structure Box (A : Atlas) (x u y v : Label) : Prop where
  a : A.Arc x u y
  b : A.Arc u y v
  c : A.Arc y v x
  d : A.Arc v x u

theorem Tri.rot (t : A.Tri x u y) : A.Tri u y x := ⟨t.b,t.c,t.a⟩
theorem Box.rot (q : A.Box x u y v) : A.Box u y v x := ⟨q.b,q.c,q.d,q.a⟩

def LocalCycle (A : Atlas) : Prop :=
  ∀ u (P : Label → Prop), (∀ x, A.edge x u → P x → P (A.turn x u)) →
    ∀ x, A.edge x u → P x → ∀ y, A.edge y u → P y

def Short (A : Atlas) : Prop :=
  ∀ x u, A.edge x u → (∃ y, A.Tri x u y) ∨ (∃ y v, A.Box x u y v)

def Full (A : Atlas) : Prop :=
  ∀ x u y, A.edge x u → A.edge u y → A.edge y x → A.Tri x u y ∨ A.Tri y u x

structure Regular (A : Atlas) : Prop where
  rev : ∀ {i j}, A.edge i j → A.edge j i
  ne : ∀ {i j}, A.edge i j → i ≠ j
  degree : ∀ i, 4 ≤ (A.nbr i).card
  cycle : A.LocalCycle
  short : A.Short
  clique : A.Full

abbrev Route := List (Label × Label)

def hit (x u : Label) : ℝ := if x = u then 1 else 0

def flux (L : Route) (i : Label) :=
  (L.map fun e => hit e.1 i - hit e.2 i).sum

def mark (x u a b : Label) : ℝ :=
  hit x a * hit u b - hit x b * hit u a

def wind (L : Route) (a b : Label) :=
  (L.map fun e => mark e.1 e.2 a b).sum

def Fits (A : Atlas) (L : Route) : Prop := ∀ e ∈ L, A.edge e.1 e.2

def Fills (A : Atlas) : Prop :=
  ∀ L : Route, A.Fits L → (∀ i, flux L i = 0) →
    ∃ p : Label → Label → ℝ, ∀ a b, A.edge a b →
      p a b = p b (A.turn a b) ∧ p a b - p b a = wind L a b

structure Sphere (A : Atlas) : Prop extends A.Regular where
  fill : A.Fills

theorem Regular.pre (h : A.Regular) (e : A.edge u y) : ∃ x, A.Arc x u y := by
  rcases h.short _ _ e with ⟨x,t⟩|⟨v,x,q⟩
  · exact ⟨_,t.c⟩
  · exact ⟨_,q.d⟩

theorem Regular.post (h : A.Regular) (e : A.edge x u) : A.edge u (A.turn x u) := by
  rcases h.short _ _ e with ⟨y,t⟩ | ⟨y,v,q⟩
  · rw [t.a.next]; exact t.b.edge
  · rw [q.a.next]; exact q.b.edge

theorem Regular.inj (h : A.Regular) (e : A.edge x u) (f : A.edge y u)
    (he : A.turn x u = A.turn y u) : x = y := by
  let g : {i // A.edge i u} → {i // A.edge i u} := fun i => ⟨A.turn i u,h.rev (h.post i.2)⟩
  have surj : Function.Surjective g := by
    rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := h.pre (h.rev hj)
    exact ⟨⟨i,hi.edge⟩,Subtype.ext hi.next⟩
  have hin := (Finite.injective_iff_surjective (f:=g)).mpr surj
  exact congrArg Subtype.val (hin (a₁ := ⟨x,e⟩) (a₂ := ⟨y,f⟩) (Subtype.ext he))

theorem Regular.no_small (h : A.Regular) (u : Label) (s : Finset Label)
    (hs : s.card ≤ 3) (hx : x ∈ s) (he : A.edge x u)
    (closed : ∀ i ∈ s, A.turn i u ∈ s) : False :=
  have sub : A.nbr u ⊆ s := fun j hj => h.cycle u (· ∈ s)
    (fun _ _ hi => closed _ hi) x he hx j (h.rev (mem_nbr.mp hj))
  have hle := (h.degree u).trans ((card_le_card sub).trans hs)
  by omega

theorem Regular.back (h : A.Regular) (e : A.edge x u) : A.turn x u ≠ x :=
  fun he => h.no_small u {x} (by simp) (by simp) e
    (fun i hi => by simp only [mem_singleton] at hi ⊢; rw [hi,he])

theorem Arc.not_rev (e : A.Arc x u y) (h : A.Regular) (r : A.Arc y u x) : False :=
  h.no_small u {x,y} ((card_insert_le _ _).trans (by simp)) (by simp) e.edge (by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> simp [e.next,r.next])

theorem Box.not_tri (q : A.Box x u y v) (h : A.Regular) (t : A.Tri x u z) : False := by
  have eq := t.a.next.symm.trans q.a.next
  subst z
  exact (h.ne q.d.edge) (q.b.next.symm.trans t.b.next)

theorem Box.dist (q : A.Box x u y v) (h : A.Regular) :
    x ≠ u ∧ x ≠ y ∧ x ≠ v ∧ u ≠ y ∧ u ≠ v ∧ y ≠ v :=
  ⟨h.ne q.a.edge, fun e => h.back q.a.edge (q.a.next.trans e.symm), h.ne (h.rev q.d.edge),
    h.ne q.b.edge, fun e => h.back q.b.edge (q.b.next.trans e.symm), h.ne q.c.edge⟩

theorem Box.diag (q : A.Box x u y v) (h : A.Regular) : ¬A.edge x y := by
  intro e
  rcases h.clique _ _ _ q.a.edge q.b.edge (h.rev e) with t|t
  · exact q.not_tri h t
  · exact q.a.not_rev h t.a

end Atlas
end T22.Drawing

end

/-! The initial A07 presentation, extracted from the dart drawing. -/

noncomputable section
open T22.DrawingCounts Matrix Finset
open scoped Classical
namespace T22.Drawing
variable {E F : Type} {Y : Config} {M : Map E F}

def Contacts.pick (h : Contacts Y M) (i j : Label) (e : Adj Y i j) :=
  Classical.choose ((h.edges i j).mp e)

theorem Contacts.pick_spec (h : Contacts Y M) (i j : Label) (e : Adj Y i j) :
    M.src (h.pick i j e) = i ∧ target M (h.pick i j e) = j :=
  Classical.choose_spec ((h.edges i j).mp e)

theorem Contacts.pick_dart (h : Contacts Y M) (d : Dart E) (e : Adj Y (M.src d) (target M d)) :
    h.pick _ _ e = d :=
  h.simple _ _ (h.pick_spec _ _ e).1 (h.pick_spec _ _ e).2

def Contacts.atlas (h : Contacts Y M) : Atlas where
  edge := Adj Y
  turn i j := if e : Adj Y i j then target M (M.step (h.pick i j e)) else i

theorem Contacts.recover (h : Contacts Y M) (d : Dart E) :
    h.atlas.turn (M.src d) (target M d) = target M (M.step d) := by
  simp only [atlas, dif_pos (show Adj Y (M.src d) (target M d) from h.adj d),h.pick_dart]

theorem Contacts.arc (h : Contacts Y M) (d : Dart E) :
    h.atlas.Arc (M.src d) (M.src (M.step d)) (M.src (M.step (M.step d))) := by
  rw [M.step_src (M.step d),M.step_src d]
  exact ⟨h.adj d,h.recover d⟩

theorem Contacts.tri (h : Contacts Y M) {x u y : Label} (t : Triangle M x u y) : h.atlas.Tri x u y := by
  obtain ⟨d,rfl,rfl,rfl,e⟩ := t
  exact ⟨h.arc d, by simpa only [e] using h.arc (M.step d),
    by simpa only [e] using h.arc (M.step (M.step d))⟩

theorem Contacts.box (h : Contacts Y M) {x u y v : Label} (q : Quad M x u y v) : h.atlas.Box x u y v := by
  obtain ⟨d,rfl,rfl,rfl,rfl,e⟩ := q
  exact ⟨h.arc d,h.arc (M.step d),by simpa only [e] using h.arc (M.step (M.step d)),
    by simpa only [e] using h.arc (M.step (M.step (M.step d)))⟩

theorem Contacts.local_cycle (h : Contacts Y M) : h.atlas.LocalCycle := by
  intro u P hp x hx px y hy
  obtain ⟨d,hd,tx⟩ := (h.edges _ _).mp (h.reverse hx)
  obtain ⟨e,he,ty⟩ := (h.edges _ _).mp (h.reverse hy)
  have hh : P (target M d) := by rw [target,tx]; exact px
  have hn (n : ℕ) : M.src ((rotate M)^[n] d) = u ∧ P (target M ((rotate M)^[n] d)) := by
    induction n with
    | zero => exact ⟨hd,hh⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(rotate_src M _).trans ih.1,?_⟩
      have e := h.recover (rev ((rotate M)^[n] d))
      have ax : h.atlas.edge (target M ((rotate M)^[n] d)) u := by
        rw [← ih.1]; exact h.reverse (h.adj _)
      have ha := hp _ ax ih.2
      simp only [target,rev_rev,ih.1] at e
      rw [target,rotate,← e]; exact ha
  obtain ⟨n,eq⟩ := M.src_cycle d e (hd.trans he.symm)
  rw [←ty,←eq]; exact (hn n).2

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem Contacts.regular (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) : h.atlas.Regular := by
  have n (i : Label) : h.atlas.nbr i = neighbors Y i := by
    ext j; rw [Atlas.mem_nbr]; rfl
  refine ⟨fun e => h.reverse e,fun e => Ne.symm (mem_neighbors.mp e).1,
    fun i => by rw [n]; exact hd.lower i,h.local_cycle,?_,?_⟩
  · intro x u xu
    obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp xu
    rw [← M.step_src]
    rcases close_short h hd K hr d with e|e
    · exact Or.inl ⟨_,h.tri ⟨d,rfl,rfl,rfl,e⟩⟩
    · exact Or.inr ⟨_,_,h.box ⟨d,rfl,rfl,rfl,rfl,e⟩⟩
  · exact fun i j k a b c => (fac i j k a b c).imp h.tri h.tri

open Atlas

omit [Fintype F] [DecidableEq F] in
theorem Contacts.route (h : Contacts Y M) (L : Route) (fit : h.atlas.Fits L) :
    ∃ z : E → ℝ, (∀ v, (grad M.src)ᵀ.mulVecLin z v = flux L v) ∧
      ∀ d, value z d = wind L (M.src d) (target M d) := by
  induction L with
  | nil => exact ⟨0,by simp [flux],by simp [value,wind]⟩
  | cons ij L ih =>
    obtain ⟨z,hz,he⟩ := ih (fun e eh => fit e (List.mem_cons_of_mem _ eh))
    obtain ⟨d,hi,hj⟩ := (h.edges _ _).mp (fit ij List.mem_cons_self)
    have ej : target M d = ij.2 := hj
    refine ⟨pulse d + z,?_,?_⟩
    · intro v
      rw [map_add,Pi.add_apply,div_pulse,hz,hi,ej]
      simp [flux,hit]
    · intro k
      have e : value (pulse d + z) k = value (pulse d) k + value z k := by
        unfold value; split <;> simp [add_comm]
      rw [e, pulse_val h, hi,ej, he]
      simp [wind,mark,directed,hit,eq_comm,mul_ite,ite_and]
      split_ifs <;> simp_all

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
theorem Contacts.read_face (h : Contacts Y M) (p : F → ℝ) :
    ∃ q : Label → Label → ℝ, ∀ d : Dart E, q (M.src d) (target M d) = p (M.face d) :=
  ⟨fun x u => if e : Adj Y x u then p (M.face (h.pick x u e)) else 0,
   fun d => by simp only [dif_pos (show Adj Y (M.src d) (target M d) from h.adj d),h.pick_dart]⟩

theorem Contacts.fill (h : Contacts Y M) (K : Fan M) : h.atlas.Fills := by
  intro L fit zero
  obtain ⟨z,hz,he⟩ := h.route L fit
  have hc : z ∈ LinearMap.ker (grad M.src)ᵀ.mulVecLin :=
    LinearMap.mem_ker.mpr (funext fun i => (hz i).trans (zero i))
  obtain ⟨p,hp⟩ := integrate M K z hc
  obtain ⟨q,hq⟩ := h.read_face p
  refine ⟨q,?_⟩
  intro x u xu
  obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp xu
  have revq : q (target M d) (M.src d) = p (M.face (rev d)) := by
    simpa only [target,rev_rev] using hq (rev d)
  have ht : q (target M d) (target M (M.step d)) = p (M.face d) := by
    rw [← M.step_face d,← hq, M.step_src]; rfl
  change q (M.src d) (target M d) = q (target M d) (h.atlas.turn (M.src d) (target M d)) ∧
    q (M.src d) (target M d) - q (target M d) (M.src d) = wind L (M.src d) (target M d)
  rw [h.recover,ht,hq,revq,← he,←hp]
  rcases d with ⟨b,k⟩
  cases b <;> simp only [value,rev,grad_apply,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true] <;> simp [neg_sub]

theorem Contacts.sphere (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) : h.atlas.Sphere :=
  ⟨h.regular hd K hr fac,h.fill K⟩

end T22.Drawing

end

/-! A16. Admissible diagonals for every intermediate map. -/

noncomputable section
open Finset
open scoped Classical
namespace T22.Drawing.Atlas

variable {A : Atlas} {x u y v a b w : Label}

theorem Box.no_apex (q : A.Box x u y v) (h : A.Regular)
    (xa : A.edge x a) (ua : A.edge u a) (ya : A.edge y a) : False :=
  have t₁ := (h.clique _ _ _ q.a.edge ua (h.rev xa)).resolve_left (q.not_tri h)
  have t₂ := (h.clique _ _ _ q.b.edge ya (h.rev ua)).resolve_left (q.rot.not_tri h)
  have hs : ({x,y,a} : Finset Label).card ≤ 3 :=
    have ht : ({y,a} : Finset Label).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    (card_insert_le _ _).trans (Nat.add_le_add_right ht 1)
  h.no_small u _ hs (by simp) q.a.edge (by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl <;> simp [q.a.next,t₁.a.next,t₂.b.next])

theorem trace_at (h : A.Regular) (p : Label → Label → ℝ)
    (turn : ∀ i j, A.edge i j → p i j = p j (A.turn i j))
    (w : Label) (s : Label → ℝ)
    (jump : ∀ i, A.edge i w → p w i - p i w = s i - s (A.turn i w))
    (hwx : A.edge w x) (hwy : A.edge w y) : p w x - s x = p w y - s y := by
  refine h.cycle w (fun i => p w x - s x = p w i - s i) ?_ x (h.rev hwx) rfl y (h.rev hwy)
  intro i hi e
  linarith [jump i hi, turn i w hi]

def Avoids (x u y a w : Label) : Prop := w ≠ x ∧ w ≠ u ∧ w ≠ y ∧ w ≠ a

def circuit (x u y a : Label) : Route := [(x,u),(u,y),(y,a),(a,x)]

theorem no_flux (x u y a i : Label) : flux (circuit x u y a) i = 0 := by
  simp [flux,circuit]

theorem outer_wind (ho : Avoids x u y a w) (i : Label) : wind (circuit x u y a) w i = 0 := by
  simp [wind,circuit,mark,hit,Ne.symm ho.1,Ne.symm ho.2.1,Ne.symm ho.2.2.1,Ne.symm ho.2.2.2]

theorem Box.no_cross (q : A.Box x u y v) (h : A.Sphere)
    (xa : A.edge x a) (ya : A.edge y a) (au : a ≠ u) (av : a ≠ v)
    (ub : A.edge u b) (vb : A.edge v b) (bx : b ≠ x) (by' : b ≠ y) : False := by
  have ne : b ≠ a := fun e => q.no_apex h.toRegular xa (e ▸ ub) ya
  have vo : Avoids x u y a v :=
    ⟨h.ne q.d.edge,(q.dist h.toRegular).2.2.2.2.1.symm,(h.ne q.c.edge).symm,av.symm⟩
  have bo : Avoids x u y a b := ⟨bx,(h.ne ub).symm,by',ne⟩
  have fit : A.Fits (circuit x u y a) := by
    intro i hi
    simp [circuit] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact q.a.edge
    · exact q.b.edge
    · exact ya
    · exact h.rev xa
  obtain ⟨p,hp⟩ := h.fill _ fit (no_flux _ _ _ _)
  have t (i j) (e : A.edge i j) := (hp i j e).1
  have out {w} (o : Avoids x u y a w) (i j) (ei : A.edge w i) (ej : A.edge w j) :
      p w i = p w j := by
    simpa using trace_at h.toRegular p t w (fun _ => 0)
      (fun k ek => ((hp _ _ (h.rev ek)).2.trans (outer_wind o k)).trans (sub_zero _).symm) ei ej
  have bu := (hp _ _ (h.rev ub)).2.trans (outer_wind bo _)
  have bv := (hp _ _ (h.rev vb)).2.trans (outer_wind bo _)
  have eq (i) (e : A.edge i u) : p u i - p i u = hit i y - hit (A.turn i u) y := by
    have f : A.turn i u = y ↔ x = i := ⟨fun hi => h.inj q.a.edge e (q.a.next.trans hi.symm),
      fun hi => hi ▸ q.a.next⟩
    rw [(hp _ _ (h.rev e)).2]
    simp [wind,circuit,mark,hit,f,h.ne q.a.edge,h.ne q.b.edge,au.symm,eq_comm]
    ring
  have c := trace_at h.toRegular p t u (hit · y) eq q.b.edge ub
  simp [hit,by'] at c
  have t₁ := t _ _ q.b.edge
  have t₂ := t _ _ q.c.edge
  rw [q.b.next] at t₁
  rw [q.c.next] at t₂
  linarith [out vo _ _ q.d.edge vb,out bo _ _ (h.rev ub) (h.rev vb)]

structure Allowed (A : Atlas) (x u y v : Label) : Prop where
  box : A.Box x u y v
  exact_two : ∀ a, A.edge x a → A.edge y a → a = u ∨ a = v

theorem Box.choose (q : A.Box x u y v) (h : A.Sphere) :
    A.Allowed x u y v ∨ A.Allowed u y v x := by
  by_cases ha : ∃ a, A.edge x a ∧ A.edge y a ∧ a ≠ u ∧ a ≠ v
  · obtain ⟨a,xa,ya,au,av⟩ := ha
    refine Or.inr ⟨q.rot,fun b ub vb => ?_⟩
    by_contra hb
    exact q.no_cross h xa ya au av ub vb (fun t => hb (Or.inr t)) (fun t => hb (Or.inl t))
  · refine Or.inl ⟨q,fun b xb yb => ?_⟩
    by_contra hb
    exact ha ⟨b,xb,yb,fun t => hb (Or.inl t),fun t => hb (Or.inr t)⟩

end T22.Drawing.Atlas

end

/-! Splitting a quadrilateral along one of its admissible diagonals. -/

noncomputable section
open Finset
open scoped Classical
namespace T22.Drawing.Atlas

variable {A : Atlas} {x u y v a b c d : Label}

def split (A : Atlas) (x u y v : Label) : Atlas where
  edge i j := A.edge i j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  turn i j := if i = u ∧ j = y then x else
    if i = v ∧ j = x then y else if i = x ∧ j = y then v else
    if i = y ∧ j = x then u else A.turn i j

def Side (x u y v a b : Label) : Prop :=
  (a = x ∧ b = u) ∨ (a = u ∧ b = y) ∨ (a = y ∧ b = v) ∨ (a = v ∧ b = x)

def Diagonal (x y a b : Label) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

structure Cut (A : Atlas) (x u y v : Label) : Prop where
  sphere : A.Sphere
  allow : A.Allowed x u y v

namespace Cut
variable (s : A.Cut x u y v)
include s
theorem old : A.Box x u y v := s.allow.box
theorem reg : A.Regular := s.sphere.toRegular

theorem new : (A.split x u y v).Tri x u y ∧ (A.split x u y v).Tri y v x := by
  have q := s.old
  obtain ⟨xu,xy,xv,uy,uv,yv⟩ := q.dist s.reg
  refine ⟨⟨⟨Or.inl q.a.edge,?_⟩,⟨Or.inl q.b.edge,?_⟩,⟨Or.inr (Or.inr ⟨rfl,rfl⟩),?_⟩⟩,
    ⟨⟨Or.inl q.c.edge,?_⟩,⟨Or.inl q.d.edge,?_⟩,⟨Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩⟩⟩ <;>
    simp [split,xu,xy,xv,uy,yv,xu.symm,xy.symm,xv.symm,uy.symm,uv.symm,yv.symm,
      q.a.next,q.c.next]

theorem rev {i j} (e : (A.split x u y v).edge i j) : (A.split x u y v).edge j i := by
  rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (s.reg.rev e)
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem ne {i j} (e : (A.split x u y v).edge i j) : i ≠ j := by
  rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact s.reg.ne e
  · exact (s.old.dist s.reg).2.1
  · exact (s.old.dist s.reg).2.1.symm

theorem not_diag (e : A.edge a b) : ¬ Diagonal x y a b := by
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact s.old.diag s.reg e
  · exact s.old.diag s.reg (s.reg.rev e)

theorem away (e : A.edge a b) (hn : ¬ Side x u y v a b) :
    (A.split x u y v).turn a b = A.turn a b := by
  have ha := s.not_diag e
  simp only [split]
  rw [if_neg (fun p => hn (Or.inr (Or.inl p))),if_neg (fun p => hn (Or.inr (Or.inr (Or.inr p)))),
    if_neg (fun p => ha (Or.inl p)),if_neg (fun p => ha (Or.inr p))]

theorem next_away (e : A.Arc a b c) (hn : ¬ Side x u y v a b) : ¬ Side x u y v b c := by
  have q := s.old
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact hn (Or.inr (Or.inr (Or.inr ⟨s.reg.inj e.edge q.d.edge (e.next.trans q.d.next.symm),rfl⟩)))
  · exact hn (Or.inl ⟨s.reg.inj e.edge q.a.edge (e.next.trans q.a.next.symm),rfl⟩)
  · exact hn (Or.inr (Or.inl ⟨s.reg.inj e.edge q.b.edge (e.next.trans q.b.next.symm),rfl⟩))
  · exact hn (Or.inr (Or.inr (Or.inl ⟨s.reg.inj e.edge q.c.edge (e.next.trans q.c.next.symm),rfl⟩)))

theorem keep (e : A.Arc a b c) (hn : ¬ Side x u y v a b) :
    (A.split x u y v).Arc a b c := ⟨Or.inl e.edge,(s.away e.edge hn).trans e.next⟩

theorem tri_away (t : A.Tri a b c) : ¬ Side x u y v a b := by
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact s.old.not_tri s.reg t
  · exact s.old.rot.not_tri s.reg t
  · exact s.old.rot.rot.not_tri s.reg t
  · exact s.old.rot.rot.rot.not_tri s.reg t

theorem keep_tri (t : A.Tri a b c) : (A.split x u y v).Tri a b c :=
  ⟨s.keep t.a (s.tri_away t),s.keep t.b (s.tri_away t.rot),s.keep t.c (s.tri_away t.rot.rot)⟩

theorem keep_box (q : A.Box a b c d) (hn : ¬ Side x u y v a b) :
    (A.split x u y v).Box a b c d :=
  have n₁ := s.next_away q.a hn
  have n₂ := s.next_away q.b n₁
  have n₃ := s.next_away q.c n₂
  ⟨s.keep q.a hn,s.keep q.b n₁,s.keep q.c n₂,s.keep q.d n₃⟩

end Cut
end T22.Drawing.Atlas

end

noncomputable section
open Finset
open scoped Classical
namespace T22.Drawing.Atlas.Cut
variable {A : Atlas} {x u y v a b c d : Label}
variable (s : A.Cut x u y v)
include s

theorem covered (hs : Side x u y v a b ∨ Diagonal x y a b) :
    ∃ c, (A.split x u y v).Tri a b c := by
  rcases hs with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) | (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨_,s.new.1⟩
  · exact ⟨_,s.new.1.rot⟩
  · exact ⟨_,s.new.2⟩
  · exact ⟨_,s.new.2.rot⟩
  · exact ⟨_,s.new.2.rot.rot⟩
  · exact ⟨_,s.new.1.rot.rot⟩

theorem short : (A.split x u y v).Short := by
  intro a b e
  by_cases hn : Side x u y v a b ∨ Diagonal x y a b
  · exact Or.inl (s.covered hn)
  have old : A.edge a b := Or.resolve_right e (fun hd => hn (Or.inr hd))
  rcases s.reg.short _ _ old with ⟨c,t⟩|⟨c,d,q⟩
  · exact Or.inl ⟨c,s.keep_tri t⟩
  · exact Or.inr ⟨c,d,s.keep_box q (fun h => hn (Or.inl h))⟩

theorem at_diagonal (ha : (A.split x u y v).edge x a)
    (hb : (A.split x u y v).edge y a) : a = u ∨ a = v := by
  have ax := s.ne ha
  have ay := s.ne hb
  exact s.allow.exact_two a
    (Or.resolve_right ha (fun t => t.elim (fun e => ay e.2.symm) (fun e => ax e.2.symm)))
    (Or.resolve_right hb (fun t => t.elim (fun e => ay e.2.symm) (fun e => ax e.2.symm)))

theorem full : (A.split x u y v).Full := by
  let B := A.split x u y v
  have f {a b c} (ab : Diagonal x y a b) (bc : B.edge b c) (ca : B.edge c a) :
      B.Tri a b c ∨ B.Tri c b a := by
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases s.at_diagonal (s.rev ca) bc with rfl|rfl
      · exact Or.inr s.new.1.rot
      · exact Or.inl s.new.2.rot.rot
    · rcases s.at_diagonal bc (s.rev ca) with rfl|rfl
      · exact Or.inl s.new.1.rot.rot
      · exact Or.inr s.new.2.rot
  intro a b c ab bc ca
  rcases show A.edge a b ∨ Diagonal x y a b from ab with ab'|e
  · rcases show A.edge b c ∨ Diagonal x y b c from bc with bc'|e
    · rcases show A.edge c a ∨ Diagonal x y c a from ca with ca'|e
      · exact (s.reg.clique _ _ _ ab' bc' ca').imp s.keep_tri s.keep_tri
      · exact (f e ab bc).imp (fun t => t.rot) (fun t => t.rot.rot)
    · exact (f e ca ab).imp (fun t => t.rot.rot) (fun t => t.rot)
  · exact f e bc ca

theorem cycle : (A.split x u y v).LocalCycle := by
  intro j P next i e hi
  have advance {a b c} (t : (A.split x u y v).Arc a b c) (eq : b = j) (h : P a) : P c := by
    subst b
    exact t.next ▸ next _ t.edge h
  have old (k) (ek : A.edge k j) (hk : P k) : P (A.turn k j) := by
    by_cases inQ : Side x u y v k j
    · rcases inQ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [s.old.a.next]; exact advance s.new.1.a rfl hk
      · rw [s.old.b.next]; exact advance s.new.2.c rfl (advance s.new.1.b rfl hk)
      · rw [s.old.c.next]; exact advance s.new.2.a rfl hk
      · rw [s.old.d.next]; exact advance s.new.1.c rfl (advance s.new.2.b rfl hk)
    · rw [← s.away ek inQ]; exact next _ (Or.inl ek) hk
  obtain ⟨r,er,hr⟩ : ∃ r, A.edge r j ∧ P r := by
    rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨i,e,hi⟩
    · exact ⟨_,s.reg.rev s.old.c.edge,advance s.new.2.c rfl hi⟩
    · exact ⟨_,s.reg.rev s.old.a.edge,advance s.new.1.c rfl hi⟩
  have all := s.reg.cycle j P old r er hr
  intro k ek
  rcases ek with ek|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact all _ ek
  · exact advance s.new.1.b rfl (all _ s.old.b.edge)
  · exact advance s.new.2.b rfl (all _ s.old.d.edge)

theorem regular : (A.split x u y v).Regular :=
  ⟨s.rev,s.ne,fun i => (s.reg.degree i).trans (card_le_card (fun _ e =>
    mem_nbr.mpr (Or.inl (mem_nbr.mp e)))),s.cycle,s.short,s.full⟩

end T22.Drawing.Atlas.Cut

end
