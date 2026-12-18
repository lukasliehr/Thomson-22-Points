import T22.RefStrongMinor

noncomputable section
namespace T22.Labelled.Seal.Case
open T22.Labelled.Kronecker MvPolynomial CAP.ThreePoint Unordered
open scoped RealInnerProductSpace

variable (g : Case) (p : Patches)

def supplement (i j k : Label) : Entry :=
  ((Patch.packAll 0 1 2 (Rank.degree g.q k) (p k)).plus
    (Patch.packAll 2 0 1 (Rank.degree g.q i) (p i))).plus
    (Patch.packAll 1 2 0 (Rank.degree g.q j) (p j))

def patchPoly (i j k : Label) : Poly :=
  Patch.polynomials 0 1 2 (Rank.degree g.q k) (p k) +
  Patch.polynomials 2 0 1 (Rank.degree g.q i) (p i) +
  Patch.polynomials 1 2 0 (Rank.degree g.q j) (p j)

def facePass (i j k : Label) :=
  triTest ((g.difference i j k).plus (g.supplement p i j k)) (g.led.net i.val j.val k.val)

theorem face_sound (ok : validStore g.rows = true) (sp : SoundPatches p)
    {Y : Config} (hs : Census.State Y g.q) (hf : Census.Full Y g.q)
    (hY : InBox (fun i j => (segment g.q i j).prod) Y)
    {i j k : Label} (h : Distinct3 i j k) (ht : Strong.face g.q i j k = true)
    (hp : g.facePass p i j k = true) : g.Bound Y p i j k :=
  let s := fun a b => (segment g.q a b).prod
  let x : Vector3 := ![(s i j).coord ⟪Y i,Y j⟫, (s i k).coord ⟪Y i,Y k⟫, (s j k).coord ⟪Y j,Y k⟫]
  have ha := hs.minimal.1
  have hX : Cube x := fun a => by
    fin_cases a
    · exact (s i j).cube (hY i j h.1)
    · exact (s i k).cube (hY i k h.2.1)
    · exact (s j k).cube (hY j k h.2.2)
  have hu : eval x ((s i j).affine 0) = ⟪Y i,Y j⟫ := (s i j).eval_affine rfl
  have hv : eval x ((s i k).affine 1) = ⟪Y i,Y k⟫ := (s i k).eval_affine rfl
  have hw : eval x ((s j k).affine 2) = ⟪Y j,Y k⟫ := (s j k).eval_affine rfl
  have hd (l : Label) : 0 < Rank.degree g.q l := (by decide : 0 < 4).trans_le (hs.deg l).1
  have e : Models triLayout (g.supplement p i j k) (g.patchPoly p i j k) :=
    ((Patch.packAll_eq 0 1 2 (hd k) (p k)).plus (Patch.packAll_eq 2 0 1 (hd i) (p i))).plus
      (Patch.packAll_eq 1 2 0 (hd j) (p j))
  have ⟨_F,he,hn⟩ := g.triangle_eq ok h
  have h₁ := tri_bound (he.plus e) hp hX
  have h₂ := hn x hX (determinant_nonneg ha x i j k hu hv hw)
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
  sub_le_iff_le_add.mpr
    ((h₁.trans_eq (map_add (eval x) _ _)).trans (add_le_add
      (((map_sub (eval x) _ _).trans_le (sub_le_self _ h₂)).trans_eq
        (g.forms.eval_triplePoly Y x i j k hu hv hw)) upper))

end T22.Labelled.Seal.Case
