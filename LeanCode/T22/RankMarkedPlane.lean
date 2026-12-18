import T22.RankMarkedQuiet

/-! Correctness of the signed plane and the selected four-label
transfer in each marked face comparison. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial
open Moment.MarkCharge
open scoped RealInnerProductSpace

variable {g : Marked} {b : Bank} {E : Extra} {Y : Config} {i j k : Label}

theorem pay_bound {F : Poly} {a : Entry} {c : ℕ} (hm : Models g.layout a F)
    (h : g.pay a c = true) {x : Vector3} (hx : Cube x) :
    ((c:ℝ) - 2^127)/10^30 ≤ eval x F :=
  let ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := Digits.bound hm g.sound hc hx
  have h₂ : ((c:ℝ)-2^127)*a.den ≤
      10^30 * (Digits.score g.layout.W g.layout.slots a.num : ℝ) :=
    by exact_mod_cast of_decide_eq_true ht
  (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hm.1 : (0:ℝ)<a.den)).mp
    (by linarith only [h₁,h₂])

theorem tilt_entry {a : Entry} {u : Poly} (h : Models g.layout a u) :
    Models g.layout (Case.tilt a) (Case.tilted u) :=
  (((Models.rat 1000000 332511 (by decide)).times h).minus
    (Models.rat 667489 332511 (by decide))).congr (by norm_num [Case.tilted])

private theorem tilted_det (x : Vector3) {u v w : Poly}
    (h : 0 ≤ Rank.Sides.det (0.817^2) (eval x u) (eval x v) (eval x w)) :
    0 ≤ eval x (determinant (Case.tilted u) (Case.tilted v) (Case.tilted w)) := by
  have he : eval x (determinant (Case.tilted u) (Case.tilted v) (Case.tilted w)) =
      (1000000/332511:ℝ)^3 * Rank.Sides.det (0.817^2) (eval x u) (eval x v) (eval x w) := by
    simp only [determinant,Case.tilted,map_add,map_mul,map_pow,map_sub,map_one,map_ofNat,
      eval_C,Rank.Sides.det]
    ring
  rw [he]
  exact mul_nonneg (by positivity) h

theorem plane (hs : Census.State Y g.q) (hf : Strong.face g.q i j k = true)
    (x : Vector3)
    (hu : eval x ((segment g.word i j).affine 0) = ⟪Y i,Y j⟫)
    (hv : eval x ((segment g.word i k).affine 1) = ⟪Y i,Y k⟫)
    (hw : eval x ((segment g.word j k).affine 2) = ⟪Y j,Y k⟫) :
    ∃ F : Poly, Models g.layout (g.bent i j k) F ∧ 0 ≤ eval x F :=
  have a := tilt_entry (g := g) (product_eq g.layout g.word i j 0)
  have c := tilt_entry (g := g) (product_eq g.layout g.word i k 1)
  have d := tilt_entry (g := g) (product_eq g.layout g.word j k 2)
  have ht := Moment.Solid.shifted hs hf
  let ⟨_,he,hp⟩ := g.sq_correct (lookup g.squareIndex i j k.val+8) 7
  by
    rw [← hu,← hv,← hw] at ht
    exact ⟨_,(g.det_eq a c d).times he,(mul_nonneg (tilted_det x ht) (hp x)).trans_eq
      (map_mul (eval x) _ _).symm⟩

def weakPoly (b : Bank) (i j k : Label) : Option (Fin 3) → Poly
  | none => 0
  | some p => poly3 (weakAdjust b i j k p)

theorem weak_model (g : Marked) (b : Bank) (i j k : Label) (p : Option (Fin 3)) :
    Models g.layout (g.weakTerm b i j k p) (weakPoly b i j k p) :=
  match p with
  | none => Models.zero
  | some _ => pack3_eq _ _

theorem split_transfer (b : Bank) (w : ℕ) (hs : Census.State Y g.q)
    (hf : Strong.face g.q i j k = true) (ij : i < j) (jk : j < k) :
    Q b w Y i j k = eval (triple w Y i j k) (poly3 (adjust b i j k)) +
      eval (triple w Y i j k) (weakPoly b i j k (split Y i j k)) := by
  classical
  obtain ⟨⟨a,c⟩,d⟩ := show (Rank.Labels.edge g.q i j = true ∧ Rank.Labels.edge g.q i k = true)
      ∧ Rank.Labels.edge g.q j k = true from by simpa only [Strong.face,Bool.and_eq_true] using hf
  have a' := (Rank.edge_swap g.q j i).trans a
  have c' := (Rank.edge_swap g.q k i).trans c
  have d' := (Rank.edge_swap g.q k j).trans d
  have e₀ : active Y i j k 0 = (⟪Y i,Y j⟫ < 0.475) := rfl
  have e₁ : active Y i j k 1 = (⟪Y i,Y k⟫ < 0.475) := rfl
  have e₂ : active Y i j k 2 = (⟪Y j,Y k⟫ < 0.475) := rfl
  simp only [Q,if_pos (And.intro ij jk),Fin.sum_univ_three,e₀,e₁,e₂,split,eval3]
  by_cases h : ⟪Y i,Y j⟫ < 0.475
  · have h' := (hs.independent i j k a c d h).not_gt
    have h'' := (hs.independent j i k a' d c ((real_inner_comm _ _).trans_lt h)).not_gt
    simp only [h,h',h'',if_true,if_false,weakPoly,eval3,add_zero,zero_add]
    rfl
  · by_cases f : ⟪Y i,Y k⟫ < 0.475
    · have f' : ¬ ⟪Y j,Y k⟫ < 0.475 :=
        ((hs.independent k i j c' d' a ((real_inner_comm _ _).trans_lt f)).trans_eq
          (real_inner_comm _ _)).not_gt
      simp only [h,f,f',if_true,if_false,weakPoly,eval3,add_zero,zero_add]
      rfl
    · by_cases e : ⟪Y j,Y k⟫ < 0.475
      · simp only [h,f,e,if_true,if_false,weakPoly,eval3,add_zero,zero_add]
        rfl
      · simp only [h,f,e,if_true,if_false,weakPoly,map_zero,add_zero,zero_add]
        rfl

end T22.Labelled.Seal.Marked
