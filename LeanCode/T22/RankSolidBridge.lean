import T22.RankSolidCheck

/-! For ordinary triples the moment correction is enough. On a face
subtract the shifted-determinant family of squares and add the three
oriented angular supports before checking the coefficient bound. -/
noncomputable section
namespace T22.Labelled.Seal.Case
open Kronecker Entry MvPolynomial Factory
open CAP.ThreePoint Unordered
open Moment.QuadCharge
open scoped RealInnerProductSpace

def tilted (u : Poly) := C (1000000/332511 : ℝ) * u - C (667489/332511 : ℝ)

theorem tilt_model {a : Entry} {u : Poly} (h : Models triLayout a u) :
    Models triLayout (tilt a) (tilted u) :=
  (((Models.rat 1000000 332511 (by decide)).times h).minus
    (Models.rat 667489 332511 (by decide))).congr (by norm_num [tilted])

private theorem tilted_det (x : Vector3) {u v w : Poly}
    (h : 0 ≤ Rank.Sides.det (0.817^2) (eval x u) (eval x v) (eval x w)) :
    0 ≤ eval x (determinant (tilted u) (tilted v) (tilted w)) := by
  have he : eval x (determinant (tilted u) (tilted v) (tilted w)) =
      (1000000/332511:ℝ)^3 * Rank.Sides.det (0.817^2) (eval x u) (eval x v) (eval x w) := by
    simp only [determinant,tilted,map_add,map_mul,map_pow,map_sub,map_one,map_ofNat,
      eval_C,Rank.Sides.det]
    ring
  rw [he]
  exact mul_nonneg (by positivity) h

variable (g : Case) {Y : Config} {i j k : Label}

theorem solid_bent (hs : Census.State Y g.q) (hf : Strong.face g.q i j k = true)
    (x : Vector3)
    (hu : eval x ((segment g.q i j).prod.affine 0) = ⟪Y i,Y j⟫)
    (hv : eval x ((segment g.q i k).prod.affine 1) = ⟪Y i,Y k⟫)
    (hw : eval x ((segment g.q j k).prod.affine 2) = ⟪Y j,Y k⟫) :
    ∃ F : Poly, Models triLayout (g.bent i j k) F ∧ 0 ≤ eval x F :=
  have a := tilt_model (Seal.product_eq (tag g.q i j) 0)
  have b := tilt_model (Seal.product_eq (tag g.q i k) 1)
  have c := tilt_model (Seal.product_eq (tag g.q j k) 2)
  have ht := Moment.Solid.shifted hs hf
  let ⟨_,he,hp⟩ := g.sq_correct (lookup g.squareIndex i j k.val+8) 7
  by
    rw [← hu,← hv,← hw] at ht
    exact ⟨_,(det_eq a b c).times he,(mul_nonneg (tilted_det x ht) (hp x)).trans_eq
      (map_mul (eval x) _ _).symm⟩

theorem solid_sound (ok : validStore g.rows = true) (hq : g.q = Census.strong.row 2)
    (hs : Census.State Y g.q) (hf : Census.Full Y g.q)
    (hY : InBox (fun i j => (segment g.q i j).prod) Y)
    (ij : i < j) (jk : j < k) (hp : g.solidTest i j k = true) :
    g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
      bonus g.q Y Moment.Solid.signs i j k + Q Y i j k := by
  let s := fun a b => (segment g.q a b).prod
  let x : Vector3 := ![(s i j).coord ⟪Y i,Y j⟫, (s i k).coord ⟪Y i,Y k⟫, (s j k).coord ⟪Y j,Y k⟫]
  have h : Distinct3 i j k := ⟨ij.ne,(ij.trans jk).ne,jk.ne⟩
  have ha := hs.minimal.1
  have hX : Cube x := fun a => by
    fin_cases a
    · exact (s i j).cube (hY i j h.1)
    · exact (s i k).cube (hY i k h.2.1)
    · exact (s j k).cube (hY j k h.2.2)
  have hu : eval x ((s i j).affine 0) = ⟪Y i,Y j⟫ := (s i j).eval_affine rfl
  have hv : eval x ((s i k).affine 1) = ⟪Y i,Y k⟫ := (s i k).eval_affine rfl
  have hw : eval x ((s j k).affine 2) = ⟪Y j,Y k⟫ := (s j k).eval_affine rfl
  have hq' : eval x (poly3 (adjust i j k)) = Q Y i j k := by
    rw [eval3,Q,if_pos ⟨ij,jk⟩]
    simp only [coord,← hq]
    rfl
  obtain ⟨_F,he,hn⟩ := g.triangle_eq ok h
  have h₂ := hn x hX (determinant_nonneg ha x i j k hu hv hw)
  have base := he.plus (pack3_eq (adjust i j k))
  have minor := ((map_sub (eval x) _ _).trans_le (sub_le_self _ h₂)).trans_eq
    (g.forms.eval_triplePoly Y x i j k hu hv hw)
  unfold solidTest at hp
  dsimp only at hp
  by_cases ht : Strong.face g.q i j k = true
  · rw [if_pos ht] at hp
    obtain ⟨_,bt,bp⟩ := g.solid_bent hs ht x hu hv hw
    let p := Moment.Solid.signs
    have sp : SoundPatches p := Moment.Solid.signs_sound
    have hd (l : Label) : 0 < Rank.degree g.q l := (by decide : 0 < 4).trans_le (hs.deg l).1
    have e : Models triLayout (g.supplement p i j k) (g.patchPoly p i j k) :=
      ((Patch.packAll_eq 0 1 2 (hd k) (p k)).plus (Patch.packAll_eq 2 0 1 (hd i) (p i))).plus
        (Patch.packAll_eq 1 2 0 (hd j) (p j))
    have h₁ := tri_bound ((base.plus e).minus bt) hp hX
    let ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp ht
    let ⟨h₅,h₆⟩ := Bool.and_eq_true_iff.mp h₃
    have a := normalized_contact hs hf h₅
    have b := normalized_contact hs hf h₆
    have c := normalized_contact hs hf h₄
    have r₀ := Patch.minorant 0 1 2 x a.1 b.1 c.1 a.2 b.2 c.2 (Rank.degree g.q k) _ (sp k)
    have r₁ := Patch.minorant 2 0 1 x c.1 a.1 b.1 c.2 a.2 b.2 (Rank.degree g.q i) _ (sp i)
    have r₂ := Patch.minorant 1 2 0 x b.1 c.1 a.1 b.2 c.2 a.2 (Rank.degree g.q j) _ (sp j)
    have upper : eval x (g.patchPoly p i j k) ≤ bonus g.q Y p i j k := by
      simpa only [patchPoly,map_add,bonus,deviation,face_cyclic g.q j k i,face_cyclic g.q i j k,
        ht,if_true,Strong.corner,real_inner_comm (Y j) (Y i),real_inner_comm (Y k) (Y i),
        real_inner_comm (Y k) (Y j),Seal.coeff] using! add_le_add (add_le_add r₀ r₁) r₂
    rw [map_sub,map_add,map_add,hq'] at h₁
    rw [add_right_comm]
    exact h₁.trans ((sub_le_self _ bp).trans (add_le_add (add_le_add_left minor _) upper))
  · rw [if_neg ht] at hp
    have h₁ := tri_bound base hp hX
    have bz : bonus g.q Y Moment.Solid.signs i j k = 0 := by
      simp only [bonus,deviation,face_cyclic g.q j k i,face_cyclic g.q i j k,ht,Bool.false_eq_true,if_false,add_zero]
    rw [bz,add_zero]
    rw [map_add,hq'] at h₁
    exact h₁.trans (add_le_add_left minor _)

end T22.Labelled.Seal.Case
