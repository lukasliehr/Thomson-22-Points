import T22.RefOrbitEvaluate
import T22.MomentRim
import T22.MomentSigns

noncomputable section
namespace T22.WeakOrbit
open Census Rank.Labels Price.Stages Moment.Rim Labelled.Kronecker
open scoped RealInnerProductSpace Classical

def inserted (Y : Config) (e : Edge) := edge refCode e.1 e.2 = true ∧ t Y e < 0.475
def liveSide (Y : Config) (u : Tri) (i : Axis) := inserted Y (side u i)
def between (p : Option Axis) (i : Axis) (x : ℝ) :=
  ((if p = none then 475000 else if p = some i then 334978 else 515000 : ℕ) : ℝ) / 1000000 ≤ x ∧
  x ≤ ((if p = some i then 475000 else 795000 : ℕ) : ℝ) / 1000000

structure Mode (Y : Config) (u : Tri) (p : Option Axis) : Prop where
  valid : face u = true ∨ p = none
  active : face u = true → ∀ i, liveSide Y u i ↔ p = some i
  bounds : face u = true → ∀ i, between p i (t Y (side u i))

variable {Y : Config} {k : Fin 4} {e f : Edge} {s : G} {w : ℕ}
theorem inserted_move (h : fits w e f s) (Y : Config) :
    inserted (Y ∘ sample s) e ↔ inserted Y f := by
  unfold inserted
  rw [fits_product h,permutes s e.1 e.2 |>.1]
  change (edge refCode (shift e s).1 (shift e s).2 = true ∧ _) ↔ _
  rcases h.1 with e' | e'
  · rw [e']
  · rw [e']; simp only [Prod.fst_swap,Prod.snd_swap,Rank.edge_swap refCode f.2 f.1]

theorem eligible (h : Live k Y) (he : inserted Y e) : permitted k e = true :=
  Bool.and_eq_true_iff.mpr ⟨he.1,decide_eq_true (le_of_not_gt fun z =>
    h.first.2 _ z ⟨e.1,e.2,he.1,he.2,rfl⟩)⟩

theorem edge_side {u : Tri} (hf : face u = true) (i : Axis) :
    edge refCode (side u i).1 (side u i).2 = true := by
  rcases Bool.and_eq_true_iff.mp hf with ⟨a,b⟩
  rcases Bool.and_eq_true_iff.mp a with ⟨c,d⟩
  fin_cases i
  · exact c
  · exact d
  · exact b

theorem restrictions (h : Live k Y) (u : Tri) (hf : face u = true) (i : Axis)
    (hi : liveSide Y u i) : ∀ j, between (some i) j (t Y (side u j)) := by
  obtain ⟨a,b,c⟩ := u
  rcases Bool.and_eq_true_iff.mp hf with ⟨p,q⟩
  rcases Bool.and_eq_true_iff.mp p with ⟨r,s⟩
  have e : Strong.face refCode a c b = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨s,r⟩,(Rank.edge_swap _ _ _).trans q⟩
  have f : Strong.face refCode b c a = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨q,(Rank.edge_swap _ _ _).trans r⟩,
      (Rank.edge_swap _ _ _).trans s⟩
  fin_cases i
  · have R := Moment.Rim.side h.s h.c.gaps hf hi.2
    intro j
    fin_cases j
    · exact (by have res := R.ab; norm_num [between,Option.some_ne_none,Set.mem_Icc] at res ⊢; exact res)
    · exact (by have res := R.ac; norm_num [between,Option.some_ne_none,Set.mem_Icc] at res ⊢; exact res)
    · exact (by have res := R.bc; norm_num [between,Option.some_ne_none,Set.mem_Icc] at res ⊢; exact res)
  · have R := Moment.Rim.side h.s h.c.gaps e hi.2
    intro j
    fin_cases j
    · exact (by have res := R.ac; norm_num [between,Option.some_ne_none,Set.mem_Icc] at res ⊢; exact res)
    · exact (by have res := R.ab; norm_num [between,Option.some_ne_none,Set.mem_Icc] at res ⊢; exact res)
    · have H := R.bc
      rw [real_inner_comm] at H
      norm_num [between,Option.some_ne_none,Set.mem_Icc] at H ⊢; exact H
  · have R := Moment.Rim.side h.s h.c.gaps f hi.2
    have H := R.ac
    have T := R.bc
    rw [real_inner_comm] at H T
    intro j
    fin_cases j
    · exact (by have res := H; norm_num [between,Option.some_ne_none,Set.mem_Icc] at res ⊢; exact res)
    · exact (by have res := T; norm_num [between,Option.some_ne_none,Set.mem_Icc] at res ⊢; exact res)
    · exact (by have res := R.ab; norm_num [between,Option.some_ne_none,Set.mem_Icc] at res ⊢; exact res)

theorem choose_mode (h : Live k Y) (u : Tri)
    (he : ∀ i, (side u i).1 ≠ (side u i).2) : ∃ p, Mode Y u p := by
  by_cases hf : face u = true
  · by_cases cut : ∃ i, liveSide Y u i
    · obtain ⟨i,hi⟩ := cut
      have hr := restrictions h u hf i hi
      refine ⟨some i,.inl hf,fun _ j => ?_,fun _ => hr⟩
      by_cases e : i = j
      · subst j; exact iff_of_true hi rfl
      · have low := (hr j).1
        norm_num [between,e,Option.some_ne_none] at low
        exact iff_of_false (fun x => by have := x.2; linarith) (by simp [e])
    · refine ⟨none,.inl hf,fun _ i => iff_of_false (fun h => cut ⟨i,h⟩) (by simp),fun _ i => ?_⟩
      have low : 0.475 ≤ t Y (side u i) :=
        le_of_not_gt (fun s => cut ⟨i,edge_side hf i,s⟩)
      have upper := h.s.cap _ _ (he i)
      norm_num [between,t,show (none : Option Axis) ≠ some i by simp] at low upper ⊢
      exact ⟨low,upper⟩
  · exact ⟨none,.inr rfl,fun a => (hf a).elim,fun a => (hf a).elim⟩

end T22.WeakOrbit
