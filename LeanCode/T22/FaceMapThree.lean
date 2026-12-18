import T22.FaceMapStats

/- Adapted for the contact graph of 22 points from the corresponding T17 map proofs. -/

/-! Transitions between two colors in the cyclic order at a vertex. -/

noncomputable section
open T22.DrawingCounts
namespace T22.Drawing
variable {E F : Type} {Y : Config} {M : Map E F} {x y u v : Label}

def PairEdge (Y : Config) (u v i j : Label) :=
  (i ≠ u ∧ i ≠ v) ∧ (j ≠ u ∧ j ≠ v) ∧ Adj Y i j

abbrev AvoidPair (Y : Config) (u v : Label) := Relation.ReflTransGen (PairEdge Y u v)

def Stable (Y : Config) (u v : Label) (P : Label → Prop) : Prop :=
  ∀ i j, PairEdge Y u v i j → (P i ↔ P j)

theorem hit_neighbor (h : Contacts Y M) {P : Label → Prop} (stable : Stable Y u v P)
    (hx : x ≠ u ∧ x ≠ v) (path : Avoid Y v x u) :
    ∃ i, Adj Y u i ∧ i ≠ v ∧ (P i ↔ P x) := by
  have hit (z : Label) (p : Avoid Y v x z) :
      (∃ i, Adj Y u i ∧ i ≠ v ∧ (P i ↔ P x)) ∨
      (z ≠ u ∧ z ≠ v ∧ (P z ↔ P x)) := by
    induction p with
    | refl => exact Or.inr ⟨hx.1,hx.2,Iff.rfl⟩
    | @tail a b _ hab ih =>
      rcases ih with hit|⟨ha,ha',he⟩
      · exact Or.inl hit
      by_cases e : b = u
      · exact Or.inl ⟨a,e ▸ h.reverse hab.2.2,ha',he⟩
      · exact Or.inr ⟨e,hab.2.1,(stable a b ⟨⟨ha,ha'⟩,⟨e,hab.2.1⟩,hab.2.2⟩).symm.trans he⟩
  exact (hit u path).resolve_right (fun hh => hh.1 rfl)

theorem rotate_change (M : Map E F) (P : Dart E → Prop) (d e : Dart E)
    (hd : M.src d = u) (he : M.src e = u) (pd : P d) (pe : ¬ P e) :
    ∃ i, M.src i = u ∧ P i ∧ ¬ P (rotate M i) := by
  by_contra h
  obtain ⟨n,hn⟩ := M.src_cycle d e (hd.trans he.symm)
  have all (k : ℕ) : M.src ((rotate M)^[k] d) = u ∧ P ((rotate M)^[k] d) := by
    induction k with
    | zero => exact ⟨hd,pd⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(rotate_src _ _).trans ih.1, Classical.byContradiction fun bad => h ⟨_,ih.1,ih.2,bad⟩⟩
  exact pe (hn ▸ (all n).2)

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

theorem corner_forces_quad (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) {P : Label → Prop} (stable : Stable Y u v P)
    (hc : Corner M x u y) (hx : x ≠ v) (hy : y ≠ v) (neq : ¬ (P x ↔ P y)) :
    Quad M x u y v := by
  have hx' := (mem_neighbors.mp (h.reverse (hc.adj h).1)).1
  have hy' := (mem_neighbors.mp (hc.adj h).2).1
  obtain ⟨d,rfl,rfl,rfl⟩ := hc
  rcases close_short h hd K hr d with he|he
  · have adj := (h.edges _ _).mpr ⟨M.step (M.step d),rfl,(M.step_src _).symm.trans (congrArg M.src he)⟩
    exact False.elim (neq (stable _ _ ⟨⟨hx',hx⟩,⟨hy',hy⟩,h.reverse adj⟩))
  · let z := M.src (M.step (M.step (M.step d)))
    have q : Quad M (M.src d) (M.src (M.step d)) (M.src (M.step (M.step d))) z :=
      ⟨d,rfl,rfl,rfl,rfl,he⟩
    have hz : z = v := by
      by_contra bad
      have hz' : z ≠ M.src (M.step d) := h.no_return hd (M.step d)
      have a := stable _ z ⟨⟨hx',hx⟩,⟨hz',bad⟩,h.reverse (q.turn.turn.corner.adj h).2⟩
      have b := stable _ z ⟨⟨hy',hy⟩,⟨hz',bad⟩,(q.turn.corner.adj h).2⟩
      exact neq (a.trans b.symm)
    exact hz ▸ q

theorem two_quads (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M)
    {P : Label → Prop} (stable : Stable Y u v P)
    {i j : Label} (ai : Adj Y u i) (aj : Adj Y u j)
    (iv : i ≠ v) (jv : j ≠ v) (pi : P i) (pj : ¬ P j) :
    ∃ x y z w, Quad M x u y v ∧ Quad M z u w v ∧ P x ∧ ¬ P y ∧ ¬ P z ∧ P w := by
  obtain ⟨d,hd',rfl⟩ := (h.edges _ _).mp ai
  obtain ⟨e,he',rfl⟩ := (h.edges _ _).mp aj
  let ink (k : Dart E) := if target M k = v then P (target M (rotate M k)) else P (target M k)
  have id' : ink d := by simpa [ink,target,iv] using pi
  have ie' : ¬ink e := by simpa [ink,target,jv] using pj
  obtain ⟨a,ha,pa,qa⟩ := rotate_change M ink d e hd' he' id' ie'
  obtain ⟨b,hb,pb,qb⟩ := rotate_change M (fun k => ¬ink k) e d he' hd' ie' (not_not.mpr id')
  have ch (k : Dart E) (hk : M.src k = u) (ne : ¬ (ink k ↔ ink (rotate M k)))
      (ht : target M (rotate M k) ≠ v) :
      Quad M (target M k) u (target M (rotate M k)) v := by
    have hs : target M k ≠ v := by
      intro hs
      exact ne (by simp [ink,hs,ht])
    exact corner_forces_quad h hd K hr stable (corner_iff.mpr ⟨k,hk,rfl,rfl⟩) hs ht
      (by simpa [ink,hs,ht] using ne)
  have na : ¬ (ink a ↔ ink (rotate M a)) := fun hp => qa (hp.mp pa)
  have nb : ¬ (ink b ↔ ink (rotate M b)) := fun hp => qb (fun t => pb (hp.mpr t))
  have huv : ¬ Adj Y u v := by
    by_cases fa : target M (rotate M a) = v
    · have fb : target M (rotate M b) ≠ v := by
        intro fb
        have hrot := h.simple (rotate M a) (rotate M b) (by rw [rotate_src,rotate_src,ha,hb])
          (fa.trans fb.symm)
        exact qa (hrot.symm ▸ not_not.mp qb)
      exact (ch b hb nb fb).no_diagonal h hd fac
    · exact (ch a ha na fa).no_diagonal h hd fac
  have clean (k : Dart E) (hk : M.src k = u) : target M k ≠ v :=
    fun t => huv ((h.edges _ _).mpr ⟨k,hk,t⟩)
  have ak := clean _ ((rotate_src M a).trans ha)
  have bk := clean _ ((rotate_src M b).trans hb)
  refine ⟨_,_,_,_,ch a ha na ak,ch b hb nb bk,?_,?_,?_,?_⟩
  · simpa [ink,clean a ha] using pa
  · simpa [ink,ak] using qa
  · simpa [ink,clean b hb] using pb
  · simpa [ink,bk] using qb

end T22.Drawing

end

/-! A06.  Three-connectivity without a Jordan-curve argument.
The two transitions of a binary coloring are sufficient, even if a
component occurs in several blocks around a vertex. -/

noncomputable section
open T22.DrawingCounts Finset
namespace T22.Drawing

def FourConnected (Y : Config) : Prop :=
  ∀ u v, u ≠ v → ¬Adj Y u v → ∀ s : Finset Label, s.card = 4 →
    (∀ x ∈ s, Adj Y u x ∧ Adj Y v x) → ∀ a ∈ s, ∀ b ∈ s,
      Relation.ReflTransGen (fun i j => i ∈ s ∧ j ∈ s ∧ Adj Y i j) a b

variable {E F : Type} {Y : Config} {M : Map E F} {x y z w u v : Label}

theorem Quad.common (q : Quad M x u y v) (h : Contacts Y M) :
    (Adj Y u x ∧ Adj Y v x) ∧ (Adj Y u y ∧ Adj Y v y) :=
  ⟨⟨h.reverse (q.corner.adj h).1,(q.turn.turn.corner.adj h).2⟩,
   ⟨(q.corner.adj h).2,h.reverse (q.turn.corner.adj h).2⟩⟩

theorem avoid_stable (h : Contacts Y M) (u v x : Label) : Stable Y u v (AvoidPair Y u v x) :=
  fun _ _ e => ⟨fun p => p.tail e, fun p => p.tail ⟨e.2.1,e.1,h.reverse e.2.2⟩⟩

variable [Fintype E]

theorem four_obstruction (h : Contacts Y M) (hd : Degrees Y) (fac : Facial Y M)
    (hc : FourConnected Y) (huv : u ≠ v)
    {P : Label → Prop} (stable : Stable Y u v P)
    (q₁ : Quad M x u y v) (q₂ : Quad M z u w v)
    (px : P x) (py : ¬P y) (pz : ¬P z) (pw : P w) : False := by
  have xw : x ≠ w := by
    intro e
    subst w
    exact q₁.turn.turn.turn.corner.not_rev h hd q₂.turn.corner
  have yz : y ≠ z := by
    intro e
    subst z
    exact q₁.turn.corner.not_rev h hd q₂.turn.turn.turn.corner
  have xy : x ≠ y := fun e => py (e ▸ px)
  have xz : x ≠ z := fun e => pz (e ▸ px)
  have yw : y ≠ w := fun e => py (e.symm ▸ pw)
  have zw : z ≠ w := fun e => pz (e.symm ▸ pw)
  let s : Finset Label := {x,y,z,w}
  have hs : s.card = 4 := by simp [s,xy,xz,xw,yz,yw,zw]
  have adj (a) (ha : a ∈ s) : Adj Y u a ∧ Adj Y v a := by
    simp only [s,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact (q₁.common h).1
    · exact (q₁.common h).2
    · exact (q₂.common h).1
    · exact (q₂.common h).2
  have ne (a) (ha : a ∈ s) : a ≠ u ∧ a ≠ v :=
    ⟨(mem_neighbors.mp (adj a ha).1).1,(mem_neighbors.mp (adj a ha).2).1⟩
  have path := hc u v huv (q₁.no_diagonal h hd fac) s hs adj x (by simp [s]) y (by simp [s])
  apply py
  clear xy yz yw q₁ py
  induction path with
  | refl => exact px
  | tail _ e ih => exact (stable _ _ ⟨ne _ e.1,ne _ e.2.1,e.2.2⟩).mp ih

variable [Fintype F] [DecidableEq E] [DecidableEq F]

theorem three_connected (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (hc : FourConnected Y)
    (u v : Label) (huv : u ≠ v) {i j : Label}
    (hi : i ≠ u ∧ i ≠ v) (hj : j ≠ u ∧ j ≠ v) : AvoidPair Y u v i j := by
  by_contra bad
  have hs := avoid_stable h u v i
  obtain ⟨a,ua,av,pa⟩ := hit_neighbor h hs hi (no_cut_vertex h hd K hr v hi.2 huv)
  obtain ⟨b,ub,bv,pb⟩ := hit_neighbor h hs hj (no_cut_vertex h hd K hr v hj.2 huv)
  obtain ⟨x,y,z,w,q₁,q₂,px,py,pz,pw⟩ := two_quads h hd K hr fac hs ua ub av bv
    (pa.mpr Relation.ReflTransGen.refl) (fun t => bad (pb.mp t))
  exact four_obstruction h hd fac hc huv hs q₁ q₂ px py pz pw

end T22.Drawing

end

/-! The wheel obstruction for completion by diagonals. -/

noncomputable section
open T22.DrawingCounts Finset
namespace T22.Drawing
variable {E F : Type} {Y : Config} {M : Map E F} {x u y v z : Label}

theorem Triangle.turn (ht : Triangle M x u y) : Triangle M u y x :=
  let ⟨d,a,b,c,e⟩ := ht
  ⟨M.step d,b,c,by rw [e,a],congrArg M.step e⟩

theorem Quad.not_triangle (q : Quad M x u y v) (h : Contacts Y M) :
    ¬ Triangle M x u z := by
  obtain ⟨d,a,b,_,_,eq⟩ := q
  rintro ⟨e,a',b',_,eq'⟩
  have de := h.simple d e (a.trans a'.symm)
    (by rw [← M.step_src,← M.step_src e,b,b'])
  subst e
  rw [eq'] at eq
  exact h.no_loop d (congrArg M.src eq)

theorem Corner.next_target (hc : Corner M x u y) (h : Contacts Y M) (d : Dart E)
    (hd : M.src d = u) : target M d = x ↔ target M (rotate M d) = y := by
  obtain ⟨e,he,hx,hy⟩ := corner_iff.mp hc
  constructor
  · intro a
    have de := h.simple d e (hd.trans he.symm) (a.trans hx.symm)
    exact de.symm ▸ hy
  · intro a
    have de := h.simple (rotate M d) (rotate M e) (by rw [rotate_src,rotate_src,hd,he])
      (a.trans hy.symm)
    have t := congrArg rev (M.step.injective de)
    simp only [rev_rev] at t
    exact t.symm ▸ hx

variable [Fintype E]

theorem Quad.opposite_ne (q : Quad M x u y v) (h : Contacts Y M)
    (hd : Degrees Y) : y ≠ x :=
  let ⟨d,a,_,b,_,_⟩ := q
  fun eq => h.no_return hd d (b.trans (eq.trans a.symm))

omit [Fintype E] in
theorem no_three_corners (h : Contacts Y M) (hd : Degrees Y)
    (c₁ : Corner M x u y) (c₂ : Corner M y u z) (c₃ : Corner M z u x) : False := by
  obtain ⟨d,hd',hx,_⟩ := corner_iff.mp c₁
  have sub : neighbors Y u ⊆ {x,y,z} := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := (h.edges _ _).mp hw
    obtain ⟨n,hn⟩ := M.src_cycle d e (hd'.trans he.symm)
    have loop (m : ℕ) : M.src ((rotate M)^[m] d) = u ∧
        target M ((rotate M)^[m] d) ∈ ({x,y,z} : Finset Label) := by
      induction m with
      | zero => exact ⟨hd', by simpa only [Function.iterate_zero_apply,hx] using
          (mem_insert_self x ({y,z} : Finset Label))⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨(rotate_src _ _).trans ih.1,?_⟩
        have hj := ih.2
        simp only [mem_insert,mem_singleton] at hj ⊢
        rcases hj with e|e|e
        · exact Or.inr (Or.inl ((c₁.next_target h _ ih.1).mp e))
        · exact Or.inr (Or.inr ((c₂.next_target h _ ih.1).mp e))
        · exact Or.inl ((c₃.next_target h _ ih.1).mp e)
    rw [← hn]
    exact (loop n).2
  have ht' : ({y,z} : Finset Label).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have ht : ({x,y,z} : Finset Label).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ht' 1)
  have h4 := (hd.lower u).trans ((card_le_card sub).trans ht)
  omega

omit [Fintype E] in
theorem Quad.no_wheel (q : Quad M x u y v) (h : Contacts Y M)
    (hd : Degrees Y) (fac : Facial Y M) (xz : Adj Y x z) (uz : Adj Y u z) (yz : Adj Y y z) :
    False :=
  have e₁ := fac x u z (q.corner.adj h).1 uz (h.reverse xz)
  have e₂ := fac u y z (q.corner.adj h).2 yz (h.reverse uz)
  have t₁ := e₁.resolve_left (q.not_triangle h)
  have t₂ := e₂.resolve_left (q.turn.not_triangle h)
  no_three_corners h hd q.corner t₂.turn.corner t₁.corner

end T22.Drawing

end

/-! A local version of separation by an oriented 4-cycle.
    The potential of a face changes by one precisely across that cycle. -/

noncomputable section
open T22.DrawingCounts Matrix
namespace T22.Drawing
variable {E F : Type} {Y : Config} {M : Map E F} {x u y a : Label}

def directed (M : Map E F) (x u : Label) (d : Dart E) : ℝ :=
  (if M.src d = x ∧ target M d = u then 1 else 0) -
  (if M.src d = u ∧ target M d = x then 1 else 0)

def around (M : Map E F) (x u y a : Label) (d : Dart E) : ℝ :=
  directed M x u d + directed M u y d + directed M y a d + directed M a x d

def value (z : E → ℝ) (d : Dart E) : ℝ := if d.1 then -z d.2 else z d.2

variable [DecidableEq E]
def pulse (d : Dart E) (k : E) : ℝ := if k = d.2 then (if d.1 then -1 else 1) else 0

theorem pulse_val (h : Contacts Y M) (d e : Dart E) :
    value (pulse d) e = directed M (M.src d) (target M d) e := by
  have f : (M.src e = M.src d ∧ target M e = target M d) ↔ e = d :=
    ⟨fun p => h.simple e d p.1 p.2, fun eq => by rw [eq]; simp⟩
  have g : (M.src e = target M d ∧ target M e = M.src d) ↔ e = rev d :=
    ⟨fun p => h.simple e _ p.1 (by rw [rev_rev]; exact p.2),
      fun eq => by rw [eq]; simp [target]⟩
  rw [directed,if_congr f rfl rfl,if_congr g rfl rfl]
  rcases d with ⟨b,k⟩
  rcases e with ⟨c,l⟩
  cases b <;> cases c <;> simp [value,pulse,rev] <;> split <;> norm_num

variable [Fintype E]

theorem div_pulse (M : Map E F) (d : Dart E) (v : Label) :
    (grad M.src)ᵀ.mulVecLin (pulse d) v =
    (if M.src d = v then 1 else 0) - (if target M d = v then 1 else 0) := by
  rcases d with ⟨b,k⟩
  cases b <;> simp [pulse, target, rev, Matrix.vecMul, dotProduct,grad, ite_mul]

variable [Fintype F] [DecidableEq F]

theorem potential (h : Contacts Y M) (K : Fan M) (hxu : Adj Y x u) (huy : Adj Y u y)
    (hya : Adj Y y a) (hax : Adj Y a x) :
    ∃ p : F → ℝ, ∀ d : Dart E, p (M.face d) - p (M.face (rev d)) = around M x u y a d := by
  obtain ⟨d,dx,du⟩ := (h.edges _ _).mp hxu
  obtain ⟨e,eu,ey⟩ := (h.edges _ _).mp huy
  obtain ⟨f,fy,fa⟩ := (h.edges _ _).mp hya
  obtain ⟨g,ga,gx⟩ := (h.edges _ _).mp hax
  let z := pulse d + pulse e + pulse f + pulse g
  have hd : target M d = u := du
  have he : target M e = y := ey
  have hf : target M f = a := fa
  have hg : target M g = x := gx
  have hv : z ∈ LinearMap.ker (grad M.src)ᵀ.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext v
    simp only [z,map_add,Pi.add_apply,div_pulse,dx,eu,fy,ga,hd,he,hf,hg,Pi.zero_apply]
    ring
  obtain ⟨p,hp⟩ := integrate M K z hv
  refine ⟨p,fun i => ?_⟩
  have t : value z i = around M x u y a i := by
    have add (s t : E → ℝ) : value (s+t) i = value s i + value t i := by
      unfold value; split <;> simp [add_comm]
    simp only [z,add,pulse_val h,dx,eu,fy,ga,hd,he,hf,hg,around]
  rw [← t, ← hp]
  rcases i with ⟨b,k⟩
  cases b <;> simp only [value,rev,grad_apply,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true]; ring

omit [DecidableEq E] [Fintype E] [Fintype F] [DecidableEq F] in
theorem at_vertex (M : Map E F) (p : F → ℝ) (w : Label) (b : Dart E → ℝ)
    (he : ∀ d, M.src d = w → p (M.face d) - p (M.face (rev d)) = b d - b (rotate M d))
    (d e : Dart E) (hd : M.src d = w) (hf : M.src e = w) :
    p (M.face d) - b d = p (M.face e) - b e := by
  obtain ⟨n,hn⟩ := M.src_cycle d e (hd.trans hf.symm)
  have h (n : ℕ) : M.src ((rotate M)^[n] d) = w ∧
      p (M.face d) - b d = p (M.face ((rotate M)^[n] d)) - b ((rotate M)^[n] d) := by
    induction n with
    | zero => exact ⟨hd,rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(rotate_src _ _).trans ih.1,ih.2.trans ?_⟩
      have t := he _ ih.1
      have f (i) : M.face (rotate M i) = M.face (rev i) := M.step_face _
      rw [f]
      linarith
  rw [← hn]; exact (h n).2

def Outside (x u y a w : Label) : Prop := w ≠ x ∧ w ≠ u ∧ w ≠ y ∧ w ≠ a

omit [DecidableEq E] [Fintype E] [Fintype F] [DecidableEq F] in
theorem outside_delta {p : F → ℝ} (ht : ∀ d, p (M.face d) - p (M.face (rev d)) = around M x u y a d)
    {w : Label} (hw : Outside x u y a w) {d : Dart E} (hd : M.src d = w) :
    p (M.face d) = p (M.face (rev d)) :=
  sub_eq_zero.mp ((ht d).trans (by
    simp [around,directed,hd,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]))

omit [DecidableEq E] [Fintype E] [Fintype F] [DecidableEq F] in
theorem outside_const {p : F → ℝ} (ht : ∀ d, p (M.face d) - p (M.face (rev d)) = around M x u y a d)
    {w : Label} (hw : Outside x u y a w) {d e : Dart E} (hd : M.src d = w) (he : M.src e = w) :
    p (M.face d) = p (M.face e) := by
  simpa only [sub_zero] using (at_vertex M p w (fun _ => 0)
    (fun _ hh => by rw [outside_delta ht hw hh]; ring) d e hd he)

end T22.Drawing

end

/-! A16.  One diagonal of each quadrilateral has exactly two common contacts. -/

noncomputable section
open T22.DrawingCounts Finset
namespace T22.Drawing
variable {E F : Type} {Y : Config} {M : Map E F} {x u y v a b : Label}

theorem side_jump (h : Contacts Y M) (hc : Corner M x u y)
    {p : F → ℝ} (ht : ∀ d, p (M.face d) - p (M.face (rev d)) = around M x u y a d)
    (hna : u ≠ a) {d e : Dart E} (hd : M.src d = u) (he : M.src e = u)
    (hd' : target M d = y) (he' : target M e ≠ y) :
    p (M.face d) - 1 = p (M.face e) :=
  have ux : u ≠ x := (mem_neighbors.mp (hc.adj h).1).1
  have uy : u ≠ y := (mem_neighbors.mp (h.reverse (hc.adj h).2)).1
  have del (i : Dart E) (hi : M.src i = u) :
      p (M.face i) - p (M.face (rev i)) =
      (if target M i = y then (1:ℝ) else 0) - (if target M (rotate M i) = y then 1 else 0) := by
    rw [ht]
    simp [around,directed,hi,ux,uy,hna,← hc.next_target h i hi]
    ring
  by simpa [hd',he'] using at_vertex M p u
        (fun i => if target M i = y then (1:ℝ) else 0) del d e hd he

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

/-- A path x-a-y closes the two sides x-u-y to a cycle.  If another
    path u-b-v avoids that cycle in its interior, face potentials along
    this path force the two sides at u to have the same value. -/
theorem paths_meet (q : Quad M x u y v) (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hxa : Adj Y x a) (hya : Adj Y y a) (hau : a ≠ u) (hav : a ≠ v)
    (hub : Adj Y u b) (hvb : Adj Y v b) (hbx : b ≠ x) (hby : b ≠ y) : b = a := by
  by_contra hba
  obtain ⟨p,hp⟩ := potential h K (q.corner.adj h).1 (q.corner.adj h).2 hya (h.reverse hxa)
  have vo : Outside x u y a v :=
    ⟨(mem_neighbors.mp (h.reverse (q.turn.turn.corner.adj h).2)).1,
      q.turn.opposite_ne h hd,(mem_neighbors.mp (q.turn.corner.adj h).2).1,hav.symm⟩
  have bo : Outside x u y a b := ⟨hbx,(mem_neighbors.mp hub).1,hby,hba⟩
  obtain ⟨d,dx,du,dy,dv,_⟩ := q
  obtain ⟨e,eu,eb⟩ := (h.edges _ _).mp hub
  obtain ⟨f,fv,fb⟩ := (h.edges _ _).mp hvb
  have es : target M (M.step d) = y := (M.step_src _).symm.trans dy
  have en : target M e ≠ y := fun eq => hby (eb.symm.trans eq)
  have h₁ := side_jump h (show Corner M x u y from ⟨d,dx,du,dy⟩)
    hp hau.symm du eu es en
  have h₂ := outside_const hp vo dv fv
  have h₃ := outside_const hp bo eb fb
  have h₄ := outside_delta hp bo eb
  have h₅ := outside_delta hp vo fv
  simp only [M.step_face,rev_rev] at h₁ h₂ h₄
  linarith

theorem no_both (q : Quad M x u y v) (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (fac : Facial Y M)
    (hxa : Adj Y x a) (hya : Adj Y y a) (hau : a ≠ u) (hav : a ≠ v)
    (hub : Adj Y u b) (hvb : Adj Y v b) (hbx : b ≠ x) (hby : b ≠ y) : False :=
  have e := paths_meet q h hd K hxa hya hau hav hub hvb hbx hby
  q.no_wheel h hd fac hxa (e ▸ hub) hya

def admissibleDiagonal (Y : Config) (x y u v : Label) : Prop :=
  ¬Adj Y x y ∧ neighbors Y x ∩ neighbors Y y = {u,v}

theorem admissible_diagonal (q : Quad M x u y v) (h : Contacts Y M)
    (hd : Degrees Y) (K : Fan M) (fac : Facial Y M) :
    admissibleDiagonal Y x y u v ∨ admissibleDiagonal Y u v y x := by
  by_cases ha : ∃ a, Adj Y x a ∧ Adj Y y a ∧ a ≠ u ∧ a ≠ v
  · obtain ⟨a,hxa,hya,hau,hav⟩ := ha
    refine Or.inr ⟨q.no_diagonal h hd fac,?_⟩
    ext b
    rw [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨ub,vb⟩
      by_contra hb
      exact no_both q h hd K fac hxa hya hau hav ub vb
        (fun e => hb (Or.inr e)) (fun e => hb (Or.inl e))
    · rintro (rfl|rfl)
      · exact (q.common h).2
      · exact (q.common h).1
  · refine Or.inl ⟨q.turn.turn.turn.no_diagonal h hd fac,?_⟩
    ext a
    rw [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨xa,ya⟩
      by_contra hb
      exact ha ⟨a,xa,ya,fun e => hb (Or.inl e),fun e => hb (Or.inr e)⟩
    · rintro (rfl|rfl)
      · exact (q.turn.turn.turn.common h).2
      · exact (q.turn.turn.turn.common h).1

end T22.Drawing

end
