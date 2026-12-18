import T22.RankMarkedCompactCheck

/-! Correctness of the signed c_plane and the selected four-label
transfer in each marked face c_comparison. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial
open Moment.MarkCharge
open scoped RealInnerProductSpace

variable {g : Marked} {b : Bank} {E : Extra} {Y : Config} {i j k : Label}

theorem c_pay_bound {F : Poly} {a : Entry} {c : ℕ} (hm : Models g.slim a F)
    (h : g.c_pay a c = true) {x : Vector3} (hx : Cube x) :
    ((c:ℝ) - 2^127)/10^30 ≤ eval x F :=
  let ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := Digits.bound hm g.slim_sound hc hx
  have h₂ : ((c:ℝ)-2^127)*a.den ≤
      10^30 * (Digits.score g.slim.W g.slim.slots a.num : ℝ) :=
    by exact_mod_cast of_decide_eq_true ht
  (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hm.1 : (0:ℝ)<a.den)).mp
    (by linarith only [h₁,h₂])

theorem c_tilt_entry {a : Entry} {u : Poly} (h : Models g.slim a u) :
    Models g.slim (Case.tilt a) (Case.tilted u) :=
  (((Models.rat 1000000 332511 (by decide)).times h).minus
    (Models.rat 667489 332511 (by decide))).congr (by norm_num [Case.tilted])

private theorem c_tilted_det (x : Vector3) {u v w : Poly}
    (h : 0 ≤ Rank.Sides.det (0.817^2) (eval x u) (eval x v) (eval x w)) :
    0 ≤ eval x (determinant (Case.tilted u) (Case.tilted v) (Case.tilted w)) := by
  have he : eval x (determinant (Case.tilted u) (Case.tilted v) (Case.tilted w)) =
      (1000000/332511:ℝ)^3 * Rank.Sides.det (0.817^2) (eval x u) (eval x v) (eval x w) := by
    simp only [determinant,Case.tilted,map_add,map_mul,map_pow,map_sub,map_one,map_ofNat,
      eval_C,Rank.Sides.det]
    ring
  rw [he]
  exact mul_nonneg (by positivity) h

theorem c_plane (hs : Census.State Y g.q) (hf : Strong.face g.q i j k = true)
    (x : Vector3)
    (hu : eval x ((segment g.word i j).affine 0) = ⟪Y i,Y j⟫)
    (hv : eval x ((segment g.word i k).affine 1) = ⟪Y i,Y k⟫)
    (hw : eval x ((segment g.word j k).affine 2) = ⟪Y j,Y k⟫) :
    ∃ F : Poly, Models g.slim (g.c_bent i j k) F ∧ 0 ≤ eval x F :=
  have a := c_tilt_entry (g := g) (product_eq g.slim g.word i j 0)
  have c := c_tilt_entry (g := g) (product_eq g.slim g.word i k 1)
  have d := c_tilt_entry (g := g) (product_eq g.slim g.word j k 2)
  have ht := Moment.Solid.shifted hs hf
  let ⟨_,he,hp⟩ := g.c_sq_correct (lookup g.squareIndex i j k.val+8) 7
  by
    rw [← hu,← hv,← hw] at ht
    exact ⟨_,(g.c_det_eq a c d).times he,(mul_nonneg (c_tilted_det x ht) (hp x)).trans_eq
      (map_mul (eval x) _ _).symm⟩

theorem c_weak_model (g : Marked) (b : Bank) (i j k : Label) (p : Option (Fin 3)) :
    Models g.slim (g.c_weakTerm b i j k p) (weakPoly b i j k p) :=
  match p with
  | none => Models.zero
  | some _ => pack3_eq _ _

end T22.Labelled.Seal.Marked

noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial
open CAP.ThreePoint Unordered Moment.MarkCharge
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000

variable {g : Marked} {b : Bank} {E : Extra} {Y : Config} {i j k : Label}

theorem c_all_splits (h : g.c_pass b E i j k = true) (hf : Strong.face g.q i j k = true) :
    ∀ p, g.c_tested b E i j k p = true := by
  simp only [c_pass,if_pos hf,Bool.and_eq_true] at h
  intro p
  cases p with
  | none => exact h.1
  | some p =>
    fin_cases p
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

theorem c_comparison (rows : validStore g.rows = true) (blank : g.empty = true)
    (s : Moment.Marked.Setup Y g.q g.word) (f : Forced Y g.q g.word)
    (ij : i < j) (jk : j < k) (h : g.c_pass b E i j k = true) :
    g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
      Q b g.word Y i j k + g.contribution E Y i j k := by
  let x := triple g.word Y i j k
  let u := (segment g.word i j).affine 0
  let v := (segment g.word i k).affine 1
  let w := (segment g.word j k).affine 2
  have d : Distinct3 i j k := ⟨ij.ne,(ij.trans jk).ne,jk.ne⟩
  have hx : Cube x := fun t => by
    fin_cases t
    · exact (segment g.word i j).cube (s.domain i j ij)
    · exact (segment g.word i k).cube (s.domain i k (ij.trans jk))
    · exact (segment g.word j k).cube (s.domain j k jk)
  have hu : eval x u = ⟪Y i,Y j⟫ := (segment g.word i j).eval_affine rfl
  have hv : eval x v = ⟪Y i,Y k⟫ := (segment g.word i k).eval_affine rfl
  have hw : eval x w = ⟪Y j,Y k⟫ := (segment g.word j k).eval_affine rfl
  obtain ⟨F,hf,hn⟩ := g.c_triangle_eq blank rows d
  have nonneg := hn x hx (determinant_nonneg s.s.minimal.1 x i j k hu hv hw)
  have base := hf.plus (pack3_eq g.slim (adjust b i j k))
  have basic := ((map_sub (eval x) _ _).trans_le (sub_le_self _ nonneg)).trans_eq
    (g.forms.eval_triplePoly Y x i j k hu hv hw)
  by_cases face : Strong.face g.q i j k = true
  · let p := split Y i j k
    have ht := c_all_splits h face p
    have hp := allowed_actual s f ij jk face
    rw [c_tested,show allowed g.word i j k p = true from hp,Bool.not_true,Bool.false_or] at ht
    obtain ⟨H,hm,hpos⟩ := c_plane s.s face x hu hv hw
    have hm' := (((base.minus hm).plus (c_weak_model g b i j k p)).plus
      (E.models g.slim g.q g.word i j k p))
    have h₀ := c_pay_bound (g := g) hm' ht hx
    rw [map_add,map_add,map_sub,map_add] at h₀
    rw [contribution,if_pos face,split_transfer (g := g) b _ s.s face ij jk]
    unfold credit Ledger.rawTriple
    rw [← add_assoc (tri (g.forms.roots Y) (g.forms.shares Y) i j k)]
    exact h₀.trans (add_le_add_left (add_le_add_left
      ((sub_le_self _ hpos).trans (add_le_add_left basic _)) _) _)
  · rw [contribution,if_neg face,add_zero]
    rw [c_pass,if_neg face] at h
    obtain ⟨hzero,h'⟩ := Bool.and_eq_true_iff.mp h
    rcases Bool.or_eq_true_iff.mp h' with e|e
    · exact free_bound blank hzero (g.free_ok b e) ij jk Y
    · have h₀ := c_pay_bound (g := g) base e hx
      rw [ordinary_transfer hzero ij jk]
      exact (h₀.trans_eq (map_add (eval x) _ _)).trans (add_le_add_left basic _)

theorem compact_bound (rows : validStore g.rows = true) (blank : g.empty = true)
    (scan : g.c_Scan b E) (s : Moment.Marked.Setup Y g.q g.word) (f : Forced Y g.q g.word) :
    ∀ i j k : Label, i < j → j < k →
      g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
        Q b g.word Y i j k + (if Strong.face g.q i j k then eval (triple g.word Y i j k)
          (E.poly g.q g.word i j k (split Y i j k)) else 0) :=
  fun i j k ij jk => c_comparison rows blank s f ij jk (g.c_scanned b E scan i j k ij jk)

#print axioms compact_bound
end T22.Labelled.Seal.Marked
