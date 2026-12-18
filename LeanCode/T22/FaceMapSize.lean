import T22.FaceMapCompletion

/- Adapted from T17.MapSize for six layers and 120 final directed edge incidences. -/
noncomputable section
open Finset T22.DrawingCounts
open scoped Classical
namespace T22.Drawing
variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
variable {Y : Config} {M : Map E F}

omit [Fintype F] in
theorem three_close (M : Map E F) (d : Dart E) (e : M.step (M.step (M.step d)) = d) :
    (boundary M (M.face d)).card ≤ 3 := by
  let s : Finset (Dart E) := {M.step (M.step d),M.step d,d}
  have reach (n : ℕ) : (⇑M.step)^[n] d ∈ s := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [s,mem_insert,mem_singleton] at ih
      rcases ih with h|h|h <;> simp [s,h,e]
  have sub : boundary M (M.face d) ⊆ s := by
    intro i hi
    obtain ⟨n,hn⟩ := M.face_cycle d i (mem_boundary.mp hi).symm
    rw [← hn]; exact reach n
  have ht : ({M.step d,d} : Finset (Dart E)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ht 1))

theorem Contacts.pending_iff (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (d : Dart E) :
    (M.src d,target M d) ∈ h.atlas.pending ↔ (boundary M (M.face d)).card = 4 := by
  rw [Atlas.mem_pending]
  have hs := h.regular hd K hr fac
  change (∃ c e, h.atlas.Box (M.src d) (M.src (rev d)) c e) ↔ _
  rw [← M.step_src]
  rcases close_short h hd K hr d with he|he
  · have t := h.tri (show Triangle M (M.src d) (M.src (M.step d)) (M.src (M.step (M.step d))) from
      ⟨d,rfl,rfl,rfl,he⟩)
    have := three_close M d he
    exact ⟨fun ⟨_,_,q⟩ => False.elim (q.not_tri hs t),fun _ => by omega⟩
  · have q := h.box (show Quad M (M.src d) (M.src (M.step d)) (M.src (M.step (M.step d)))
        (M.src (M.step (M.step (M.step d)))) from ⟨d,rfl,rfl,rfl,rfl,he⟩)
    have h₁ : M.step d ≠ d := fun e => h.no_loop _ (congrArg M.src e)
    have h₂ : M.step (M.step d) ≠ d := fun e => h.no_return hd _ (congrArg M.src e)
    have h₃ : M.step (M.step (M.step d)) ≠ d := fun e =>
      h₁ ((congrArg M.step e).symm.trans he)
    have ne (a b : Dart E) : M.step a = M.step b ↔ a = b := M.step.injective.eq_iff
    let s : Finset (Dart E) := {M.step (M.step (M.step d)),M.step (M.step d),M.step d,d}
    have eq : s.card = 4 := by simp [s,ne,h₁,h₂,h₃]
    have sub : s ⊆ boundary M (M.face d) := by
      intro i hi
      simp only [s,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> simp [M.step_face]
    have ht := small_faces h hd K hr (M.face d)
    have := card_le_card sub
    exact ⟨fun _ => by omega,fun _ => ⟨_,_,q⟩⟩

theorem Contacts.pending_count (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) :
    h.atlas.pending.card = 4 * numFaces M 4 := by
  let t := univ.filter fun d => (boundary M (M.face d)).card = 4
  have e : t.card = h.atlas.pending.card := by
    refine card_bij (fun d _ => (M.src d,target M d)) ?_ ?_ ?_
    · exact fun d hd' => (h.pending_iff hd K hr fac d).mpr (mem_filter.mp hd').2
    · exact fun d _ e _ he => h.simple d e (Prod.mk.inj he).1 (Prod.mk.inj he).2
    · rintro ⟨i,j⟩ hij
      obtain ⟨a,b,q⟩ := Atlas.mem_pending.mp hij
      obtain ⟨d,rfl,rfl⟩ := (h.edges _ _).mp q.a.edge
      exact ⟨d,mem_filter.mpr ⟨mem_univ _,(h.pending_iff hd K hr fac d).mp hij⟩,rfl⟩
  let f (d : Dart E) : ℕ := if (boundary M (M.face d)).card = 4 then 1 else 0
  have group (a : F) : ∑ d ∈ boundary M a, f d =
      4 * (if (boundary M a).card = 4 then 1 else 0) := by
    rw [sum_congr rfl (fun d (hd : d ∈ boundary M a) =>
      show f d = (if (boundary M a).card = 4 then 1 else 0) by simp only [f,mem_boundary.mp hd])]
    split_ifs with e <;> simp [e]
  rw [← e]
  have gg := (sum_fiberwise univ M.face f).symm.trans
    (sum_congr (s₁ := univ) rfl (fun a _ => group a))
  simpa only [f,t,← mul_sum,numFaces,sum_boole,Nat.cast_id] using gg

omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
theorem Contacts.atlas_degree (h : Contacts Y M) (i : Label) :
    h.atlas.degree i = degree Y i :=
  congrArg card (show h.atlas.nbr i = neighbors Y i by ext j;rw [Atlas.mem_nbr];rfl)

theorem Contacts.completed (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) :
    ∃ (T : Atlas) (n : ℕ), T.Sphere ∧ T.Pure ∧ n ≤ 6 ∧ n + Fintype.card E = 60 ∧ T.Reverse h.atlas n := by
  obtain ⟨T,n,hs,hp,he,hw⟩ := (h.sphere hd K hr fac).complete
  have hn : 54 ≤ Fintype.card E := hr.minEdges
  have hq := quad_count h hd K hr
  have hc := h.pending_count hd K hr fac
  have b : n ≤ 6 := by omega
  exact ⟨T,n,hs,hp,b,by omega,hw⟩


omit [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] in
theorem Atlas.Reverse.degree_sum {A T : Atlas} {n : ℕ} (path : T.Reverse A n) :
    ∑ i, T.degree i = (∑ i, A.degree i) + 2*n := by
  induction path with
  | start => simp
  | @erase A x u y v n s _ _ ih =>
    rw [ih]
    simp_rw [s.deg]
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    omega

theorem Contacts.root_degree_sum (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) {T : Atlas} {k : ℕ}
    (path : T.Reverse h.atlas k) (pure : T.Pure) (ht : T.Sphere) :
    ∑ i, T.degree i = 120 := by
  have hp : T.pending = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨i,j⟩ hm
    obtain ⟨_,_,q⟩ := Atlas.mem_pending.mp hm
    obtain ⟨_,t⟩ := pure _ _ q.a.edge
    exact q.not_tri ht.toRegular t
  have count {A : Atlas} {n : ℕ} (hw : T.Reverse A n) : A.pending.card = 4*n := by
    induction hw with
    | start => simp [hp]
    | erase c _ _ ih => rw [← c.pending_card,ih];omega
  have c := count path
  have e := h.pending_count hd K hr fac
  have q := quad_count h hd K hr
  rw [path.degree_sum]
  simp_rw [h.atlas_degree]
  change sumDeg Y + 2*k = 120
  have := h.twice
  omega

end T22.Drawing

