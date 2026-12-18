import T22.FaceMapDegrees

/- Adapted for the contact graph of 22 points from the corresponding T17 map proofs. -/

/-! A15. Contact degrees and simple short facial walks. -/

noncomputable section
open Finset T22.DrawingCounts
namespace T22.Drawing

variable {E F : Type}

/-- Darts are exactly the ordered adjacent pairs with no multiplicity. -/
structure Contacts (Y : Config) (M : Map E F) : Prop where
  simple : ∀ d e, M.src d = M.src e → M.src (rev d) = M.src (rev e) → d = e
  edges : ∀ i j, j ∈ neighbors Y i ↔ ∃ d, M.src d = i ∧ M.src (rev d) = j

variable {Y : Config} {M : Map E F}

theorem Contacts.adj (h : Contacts Y M) (d : Dart E) :
    M.src (rev d) ∈ neighbors Y (M.src d) := (h.edges _ _).mpr ⟨d,rfl,rfl⟩

theorem Contacts.no_loop (h : Contacts Y M) (d : Dart E) : M.src (M.step d) ≠ M.src d :=
  (M.step_src d).symm ▸ (mem_neighbors.mp (h.adj d)).1

variable [Fintype E]

def outgoing (M : Map E F) (i : Label) : Finset (Dart E) := univ.filter fun d => M.src d = i

theorem Contacts.degree_eq (h : Contacts Y M) (i : Label) : (outgoing M i).card = degree Y i := by
  refine card_bij (fun d _ => M.src (rev d)) ?_ ?_ ?_
  · exact fun d hd => (h.edges _ _).mpr ⟨d,(mem_filter.mp hd).2,rfl⟩
  · exact fun d hd e he eq => h.simple d e ((mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm) eq
  · intro j hj
    obtain ⟨d,hd,he⟩ := (h.edges _ _).mp hj
    exact ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩,he⟩

theorem Contacts.twice (h : Contacts Y M) : sumDeg Y = 2 * Fintype.card E := by
  simpa [sumDeg, ← h.degree_eq, outgoing, Dart] using
    (sum_fiberwise (univ : Finset (Dart E)) M.src (fun _ => (1:ℕ)))

theorem Contacts.no_return (h : Contacts Y M) (hd : Degrees Y) (d : Dart E) :
    M.src (M.step (M.step d)) ≠ M.src d := by
  intro he
  have hrev : M.step d = rev d := h.simple _ _ (M.step_src _) (by
    rw [rev_rev, ← M.step_src]; exact he)
  have fixed : (M.step ∘ rev) (rev d) = rev d := by simp [hrev]
  have eq : outgoing M (M.src (rev d)) = {rev d} := by
    ext e
    simp [outgoing]
    exact ⟨fun h' => by
      obtain ⟨n,hn⟩ := M.src_cycle (rev d) e h'.symm
      exact hn.symm.trans (Function.iterate_fixed fixed n),
      fun h' => congrArg M.src h'⟩
  have z := h.degree_eq (M.src (rev d))
  rw [eq,card_singleton] at z
  have k := hd.lower (M.src (rev d))
  omega

variable [DecidableEq E] [DecidableEq F]

def boundary (M : Map E F) (f : F) : Finset (Dart E) := univ.filter fun d => M.face d = f

omit [DecidableEq E] in
@[simp] theorem mem_boundary {d : Dart E} {f : F} : d ∈ boundary M f ↔ M.face d = f := by
  simp [boundary]

theorem Contacts.three (h : Contacts Y M) (hd : Degrees Y) (f : F) :
    3 ≤ (boundary M f).card := by
  obtain ⟨d,rfl⟩ := M.face_onto f
  have p : M.step d ≠ d := fun eq => h.no_loop _ (congrArg M.src eq)
  have q : M.step (M.step d) ≠ M.step d := fun eq => p (M.step.injective eq)
  have r : M.step (M.step d) ≠ d := fun eq => h.no_return hd _ (congrArg M.src eq)
  let s : Finset (Dart E) := {M.step (M.step d), M.step d, d}
  have hs : s.card = 3 := by simp [s,p,q,r]
  have he : s ⊆ boundary M (M.face d) := by
    intro e et
    simp only [s, mem_insert, mem_singleton] at et
    rcases et with rfl|rfl|rfl <;> simp [M.step_face]
  exact hs.ge.trans (card_le_card he)

theorem Contacts.simple_boundary (h : Contacts Y M) (hd : Degrees Y)
    {f : F} (hf : (boundary M f).card ≤ 4) :
    Set.InjOn M.src ↑(boundary M f) := by
  intro d hd' e he' eq
  by_contra ne
  have h₁ : M.step d ≠ d := fun e => h.no_loop _ (congrArg M.src e)
  have h₂ : M.step (M.step d) ≠ d := fun e => h.no_return hd _ (congrArg M.src e)
  have h₃ : M.step (M.step d) ≠ M.step d := fun e => h₁ (M.step.injective e)
  have h₄ : M.step d ≠ e := fun p => h.no_loop _ ((congrArg M.src p).trans eq.symm)
  have h₅ : M.step (M.step d) ≠ e := fun p => h.no_return hd _ ((congrArg M.src p).trans eq.symm)
  have h₆ : M.step e ≠ e := fun p => h.no_loop _ (congrArg M.src p)
  have h₇ : M.step e ≠ d := fun p => h.no_loop _ ((congrArg M.src p).trans eq)
  have h₈ : M.step e ≠ M.step d := fun p => ne (M.step.injective p.symm)
  have h₉ : M.step e ≠ M.step (M.step d) := fun p => h₄ (M.step.injective p.symm)
  let s : Finset (Dart E) := {M.step e, M.step (M.step d), M.step d, d, e}
  have hs : s.card = 5 := by simp [s,ne,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]
  have he : s ⊆ boundary M f := by
    intro k hk
    have a := mem_boundary.mp hd'
    have b := mem_boundary.mp he'
    simp only [s, mem_insert, mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [M.step_face,a,b]
  have := card_le_card he
  omega

end T22.Drawing

end

/-! A15. Counting the facial walks, including disconnected drawings. -/

noncomputable section
open Finset T22.DrawingCounts Module
namespace T22.Drawing
variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F}

def numFaces (M : Map E F) (n : ℕ) :=
  (univ.filter (fun f => (boundary M f).card = n)).card

def excess (M : Map E F) := ∑ f, ((boundary M f).card - 4)

omit [DecidableEq E] in
theorem face_sum (M : Map E F) : ∑ f, (boundary M f).card = 2 * Fintype.card E := by
  simpa [boundary,Dart] using (sum_fiberwise (univ : Finset (Dart E)) M.face (fun _ => (1:ℕ)))

theorem face_identity (h : Contacts Y M) (hd : Degrees Y) :
    2 * Fintype.card E + numFaces M 3 = 4 * Fintype.card F + excess M :=
  have eq (f : F) : (boundary M f).card + (if (boundary M f).card = 3 then 1 else 0) =
      4 + ((boundary M f).card - 4) := by have := h.three hd f; split <;> omega
  by simpa [sum_add_distrib,face_sum,numFaces,excess,mul_comm] using
       (sum_congr (s₁ := univ) rfl (fun f _ => eq f))

omit [DecidableEq E] in
theorem tri_incidence (M : Map E F) :
    3 * numFaces M 3 ≤ 2 * Fintype.card E :=
  have eq (f : F) : 3 * (if (boundary M f).card = 3 then 1 else 0) ≤
      (boundary M f).card := by split <;> omega
  by simpa only [← mul_sum, sum_boole, Nat.cast_id, face_sum,numFaces] using
       (sum_le_sum (s := univ) (fun f _ => eq f))

def stats (h : Contacts Y M) (hd : Degrees Y) (K : Fan M) : DrawingStats Y where
  edges := Fintype.card E
  triangles := numFaces M 3
  extraComponents := components M - 1
  excess := excess M
  twice := h.twice
  incidence := tri_incidence M
  euler := by
    have h₁ := euler M K
    have h₂ := face_identity h hd
    have h₃ := components_pos M
    omega

theorem small_faces (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (f : F) :
    (boundary M f).card = 3 ∨ (boundary M f).card = 4 :=
  have h₁ := h.three hd f
  have h₂ : excess M = 0 := hr.triQuad
  have h₃ : (boundary M f).card - 4 ≤ excess M :=
    single_le_sum (f := fun t => (boundary M t).card - 4) (fun _ _ => Nat.zero_le _) (mem_univ f)
  by omega

theorem quad_count (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) : numFaces M 4 + Fintype.card E = 60 := by
  have eq (f : F) : (if (boundary M f).card = 3 then 1 else 0 : ℕ) +
      (if (boundary M f).card = 4 then 1 else 0) = 1 := by
    rcases small_faces h hd K hr f with e|e <;> simp [e]
  have ht : numFaces M 3 + numFaces M 4 = Fintype.card F := by
    simpa [sum_add_distrib,numFaces] using sum_congr (s₁ := univ) rfl (fun f _ => eq f)
  have hc : components M - 1 = 0 := hr.connected
  have hs : excess M = 0 := hr.triQuad
  have h₁ := euler M K
  have h₂ := face_identity h hd
  have h₃ := components_pos M
  omega


def Adj (Y : Config) (i j : Label) : Prop := j ∈ neighbors Y i
abbrev Reach (Y : Config) := Relation.ReflTransGen (Adj Y)

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
theorem connected (h : Contacts Y M) (hc : components M = 1) (i j : Label) : Reach Y i j := by
  classical
  let C := LinearMap.ker (grad M.src).mulVecLin
  let one : C := ⟨fun _ => 1, (grad_ker _ _).mpr (fun _ => rfl)⟩
  have ho : one ≠ 0 := fun e => one_ne_zero (show (1:ℝ) = 0 from congrFun (congrArg Subtype.val e) i)
  let x := fun v => if Reach Y i v then (1:ℝ) else 0
  have hx : x ∈ C := (grad_ker _ _).mpr fun d => by
    have eq : Reach Y i (M.src d) ↔ Reach Y i (M.src (rev d)) :=
      ⟨fun p => p.tail (h.adj d), fun p => p.tail (by simpa [Adj] using h.adj (rev d))⟩
    simp only [x,eq]
  have hs : (⟨x,hx⟩ : C) ∈ Submodule.span ℝ ({one} : Set C) := by
    rw [(finrank_eq_one_iff_of_nonzero one ho).mp hc]
    exact Submodule.mem_top
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hs
  have eu (v) : k = x v := by
    simpa [one] using congrFun (congrArg Subtype.val hk) v
  have hh := (eu i).symm.trans (eu j)
  by_contra hn
  simp [x,hn,show Reach Y i i from Relation.ReflTransGen.refl] at hh

theorem reduced_connected (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (i j : Label) : Reach Y i j :=
  have hc : components M - 1 = 0 := hr.connected
  have hp := components_pos M
  connected h (by omega) i j

end T22.Drawing

end

/-! A15.  Removing one vertex does not disconnect the contact graph. -/

noncomputable section
open T22.DrawingCounts
namespace T22.Drawing

variable {E F : Type} {Y : Config} {M : Map E F}

def Away (Y : Config) (v i j : Label) : Prop := i ≠ v ∧ j ≠ v ∧ Adj Y i j
abbrev Avoid (Y : Config) (v : Label) := Relation.ReflTransGen (Away Y v)

theorem Contacts.reverse (h : Contacts Y M) {i j : Label} (he : Adj Y i j) : Adj Y j i := by
  obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp he
  simpa [Adj] using h.adj (rev d)

theorem avoid_symm (h : Contacts Y M) {v i j : Label} (hp : Avoid Y v i j) : Avoid Y v j i := by
  induction hp with
  | refl => exact .refl
  | tail _ he ih => exact .head ⟨he.2.1,he.1,h.reverse he.2.2⟩ ih

theorem around_face (h : Contacts Y M)
    (simple : ∀ d e, M.face d = M.face e → M.src d = M.src e → d = e) (d : Dart E) :
    Avoid Y (M.src (M.step d)) (M.src d) (M.src (M.step (M.step d))) := by
  let v := M.src (M.step d)
  let w := M.step (M.step d)
  let Q := fun j => M.src j = v ∨ Avoid Y v (M.src w) (M.src j)
  have hf : M.face w = M.face d := by simp [w,M.step_face]
  have inv (n : ℕ) : M.face ((⇑M.step)^[n] w) = M.face d ∧ Q ((⇑M.step)^[n] w) := by
    induction n with
    | zero => exact ⟨hf,Or.inr .refl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(M.step_face _).trans ih.1,?_⟩
      by_cases hv : M.src ((⇑M.step)^[n] w) = v
      · have eq := simple _ (M.step d) (ih.1.trans (M.step_face d).symm) hv
        rw [eq]
        exact Or.inr .refl
      · by_cases he : M.src (M.step ((⇑M.step)^[n] w)) = v
        · exact Or.inl he
        · exact Or.inr ((ih.2.resolve_left hv).tail ⟨hv,he,by rw [M.step_src]; exact h.adj _⟩)
  obtain ⟨n,hn⟩ := M.face_cycle w d hf
  have hd : Q d := hn ▸ (inv n).2
  exact avoid_symm h (hd.resolve_left (Ne.symm (h.no_loop d)))

theorem neighbors_linked (h : Contacts Y M)
    (simple : ∀ d e, M.face d = M.face e → M.src d = M.src e → d = e)
    {v i j : Label} (hi : Adj Y v i) (hj : Adj Y v j) : Avoid Y v i j := by
  obtain ⟨d,hd,rfl⟩ := (h.edges _ _).mp hi
  obtain ⟨e,he,rfl⟩ := (h.edges _ _).mp hj
  let rot := (⇑M.step) ∘ rev
  have hk (k : Dart E) : M.src (rot k) = M.src k := by simp [rot,M.step_src]
  have hn (n : ℕ) : M.src (rot^[n] d) = v ∧
      Avoid Y v (M.src (rev d)) (M.src (rev (rot^[n] d))) := by
    induction n with
    | zero => exact ⟨hd,.refl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have eq := (hk _).trans ih.1
      refine ⟨eq,ih.2.trans ?_⟩
      have p := around_face h simple (rev (rot^[n] d))
      rw [M.step_src (M.step _),M.step_src,rev_rev,ih.1] at p
      exact p
  obtain ⟨n,eq⟩ := M.src_cycle d e (hd.trans he.symm)
  exact eq ▸ (hn n).2

theorem delete_vertex (h : Contacts Y M)
    (simple : ∀ d e, M.face d = M.face e → M.src d = M.src e → d = e)
    (v : Label) {i j : Label} (hi : i ≠ v) (hj : j ≠ v) (p : Reach Y i j) : Avoid Y v i j := by
  obtain ⟨d,hd⟩ := M.src_onto v
  let k := M.src (rev d)
  have hk : Adj Y v k := hd ▸ h.adj d
  let f (x : Label) := if x = v then k else x
  have link (x y : Label) (e : Adj Y x y) : Avoid Y v (f x) (f y) := by
    by_cases hx : x = v
    · subst x
      have hy := (mem_neighbors.mp e).1
      simpa [f,hy] using neighbors_linked h simple hk e
    by_cases hy : y = v
    · subst y
      simpa [f,hx] using neighbors_linked h simple (h.reverse e) hk
    simpa [f,hx,hy] using (Relation.ReflTransGen.single (show Away Y v x y from ⟨hx,hy,e⟩))
  have px : Avoid Y v (f i) (f j) := by
    clear hj
    induction p with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans (link _ _ h)
  simpa [f,hi,hj] using px

variable [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
theorem no_cut_vertex (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (v : Label) {i j : Label} (hi : i ≠ v) (hj : j ≠ v) :
    Avoid Y v i j :=
  have hs (d e : Dart E) (hf : M.face d = M.face e) (he : M.src d = M.src e) : d = e :=
    have hl := small_faces h hd K hr (M.face e)
    h.simple_boundary hd (f := M.face e) (by omega) (mem_boundary.mpr hf) (mem_boundary.mpr rfl) he
  delete_vertex h hs v hi hj (reduced_connected h hd K hr i j)

end T22.Drawing

end

/-! A05–A07. Local consequences of rotation and simple facial walks. -/

noncomputable section
open T22.DrawingCounts Finset
namespace T22.Drawing
variable {E F : Type} {Y : Config} {M : Map E F}

def target (M : Map E F) (d : Dart E) := M.src (rev d)
def rotate (M : Map E F) (d : Dart E) := M.step (rev d)
@[simp] theorem rotate_src (M : Map E F) (d : Dart E) : M.src (rotate M d) = M.src d := by
  simp [rotate, M.step_src]

def Corner (M : Map E F) (x u y : Label) : Prop :=
  ∃ d, M.src d = x ∧ M.src (M.step d) = u ∧ M.src (M.step (M.step d)) = y

def Triangle (M : Map E F) (x u y : Label) : Prop :=
  ∃ d, M.src d = x ∧ M.src (M.step d) = u ∧ M.src (M.step (M.step d)) = y ∧
    M.step (M.step (M.step d)) = d

def Quad (M : Map E F) (x u y v : Label) : Prop :=
  ∃ d, M.src d = x ∧ M.src (M.step d) = u ∧ M.src (M.step (M.step d)) = y ∧
    M.src (M.step (M.step (M.step d))) = v ∧ M.step (M.step (M.step (M.step d))) = d

def Facial (Y : Config) (M : Map E F) : Prop :=
  ∀ x u y, Adj Y x u → Adj Y u y → Adj Y y x →
    Triangle M x u y ∨ Triangle M y u x

variable {x u y v : Label}

theorem corner_iff : Corner M x u y ↔
    ∃ d, M.src d = u ∧ target M d = x ∧ target M (rotate M d) = y := by
  constructor
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact ⟨rev d, (M.step_src d).symm, by simp [target], by simp [target,rotate,M.step_src]⟩
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact ⟨rev d,rfl,by simp [M.step_src], M.step_src _⟩

theorem Triangle.corner (ht : Triangle M x u y) : Corner M x u y :=
  let ⟨d,a,b,c,_⟩ := ht; ⟨d,a,b,c⟩

theorem Quad.corner (hq : Quad M x u y v) : Corner M x u y :=
  let ⟨d,a,b,c,_,_⟩ := hq; ⟨d,a,b,c⟩

theorem Quad.turn (hq : Quad M x u y v) : Quad M u y v x :=
  let ⟨d,a,b,c,e,f⟩ := hq
  ⟨M.step d,b,c,e,by rw [f,a],congrArg M.step f⟩

theorem Corner.adj (hc : Corner M x u y) (h : Contacts Y M) : Adj Y x u ∧ Adj Y u y :=
  let ⟨d,a,b,c⟩ := hc
  ⟨(h.edges _ _).mpr ⟨d,a,(M.step_src _).symm.trans b⟩,
   (h.edges _ _).mpr ⟨M.step d,b,(M.step_src _).symm.trans c⟩⟩

variable [Fintype E]

theorem Corner.not_rev (hc : Corner M x u y) (h : Contacts Y M) (hd : Degrees Y) :
    ¬ Corner M y u x := by
  intro hr
  obtain ⟨d,ad,bd,cd⟩ := corner_iff.mp hc
  obtain ⟨e,ae,be,ce⟩ := corner_iff.mp hr
  have de : rotate M d = e := h.simple _ _ (by rw [rotate_src,ad,ae]) (cd.trans be.symm)
  have ed : rotate M e = d := h.simple _ _ (by rw [rotate_src,ae,ad]) (ce.trans bd.symm)
  classical
  have sub : outgoing M u ⊆ {d,e} := by
    intro f hf
    obtain ⟨n,hn⟩ := M.src_cycle d f (ad.trans (mem_filter.mp hf).2.symm)
    have loop (n : ℕ) : (rotate M)^[n] d ∈ ({d,e} : Finset (Dart E)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases mem_insert.mp ih with eq|eq
        · simp [eq,de]
        · simp [mem_singleton.mp eq,ed]
    rw [← hn]
    exact loop n
  have hh := (card_le_card sub).trans (card_insert_le _ _)
  rw [h.degree_eq,card_singleton] at hh
  have := hd.lower u
  omega

theorem Quad.no_diagonal (hq : Quad M x u y v) (h : Contacts Y M)
    (hd : Degrees Y) (fac : Facial Y M) : ¬ Adj Y u v := by
  intro ha
  have c := hq.turn.turn.turn.corner
  rcases fac v x u (c.adj h).1 (c.adj h).2 ha with ht | ht
  · obtain ⟨d,a,b,_,_,eq⟩ := hq.turn.turn.turn
    obtain ⟨e,a',b',_,eq'⟩ := ht
    have de := h.simple d e (a.trans a'.symm)
      (by rw [← M.step_src, ← M.step_src e, b, b'])
    subst e
    rw [eq'] at eq
    exact h.no_loop d (congrArg M.src eq)
  · exact c.not_rev h hd ht.corner

variable [Fintype F] [DecidableEq E] [DecidableEq F]

theorem close_short (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (d : Dart E) :
    M.step (M.step (M.step d)) = d ∨ M.step (M.step (M.step (M.step d))) = d := by
  by_cases hp : M.step (M.step (M.step d)) = d
  · exact Or.inl hp
  right
  have hs := small_faces h hd K hr (M.face d)
  have h₁ : M.step d ≠ d := fun e => h.no_loop _ (congrArg M.src e)
  have h₂ : M.step (M.step d) ≠ d := fun e => h.no_return hd _ (congrArg M.src e)
  let s : Finset (Dart E) := {M.step (M.step (M.step d)), M.step (M.step d), M.step d,d}
  have ne (a b : Dart E) : M.step a = M.step b ↔ a = b := M.step.injective.eq_iff
  have e : s.card = 4 := by simp [s,ne,hp,h₁,h₂]
  have he : s = boundary M (M.face d) := by
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro i hi
    simp only [s,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [M.step_face]
  have ht : M.step (M.step (M.step (M.step d))) ∈ s := by rw [he]; simp [M.step_face]
  simpa [s,ne,hp,h₁,h₂] using ht

end T22.Drawing

end
