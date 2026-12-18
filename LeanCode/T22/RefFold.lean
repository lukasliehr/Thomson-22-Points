import T22.RefRun

/-! The representative only applies if every input to the packed
identity agrees. Test both directions of each feature selector.
This excludes an unsafe reuse across independently rounded factors. -/
noncomputable section
namespace T22.Labelled.Fold
open Factory T22.Labelled.Kronecker

def Edge (i j a b : Label) : Prop :=
  lo (band i j) = lo (band a b) ∧ hi (band i j) = hi (band a b) ∧
  diff (band i j) = diff (band a b) ∧
  ∀ k : Fin 6, Fast.selector i k j = Fast.selector a k b ∧ Fast.selector j k i = Fast.selector b k a

def Same (i j k a b c : Label) : Prop :=
  lookup squareLink i j k.val = lookup squareLink a b c.val ∧
  Residual.trail i j k = Residual.trail a b c ∧
  lookup shareLink i j k.val = lookup shareLink a b c.val ∧
  lookup shareLink i k j.val = lookup shareLink a c b.val ∧
  lookup shareLink j k i.val = lookup shareLink b c a.val ∧
  Edge i j a b ∧ Edge i k a c ∧ Edge j k b c

instance (i j a b : Label) : Decidable (Edge i j a b) := by unfold Edge; infer_instance
instance (i j k a b c : Label) : Decidable (Same i j k a b c) := by unfold Same; infer_instance

theorem Edge.eq {i j a b : Label} (h : Edge i j a b) (x : Fin 3) :
    product (band i j) x = product (band a b) x :=
  by simp only [product,h.1,h.2.1,h.2.2.1]

theorem Edge.swap {i j a b : Label} (h : Edge i j a b) : Edge j i b a :=
  by simpa only [Edge,band_swap j i,band_swap b a] using
    (show lo (band i j) = lo (band a b) ∧ hi (band i j) = hi (band a b) ∧
      diff (band i j) = diff (band a b) ∧ ∀ k : Fin 6,
        Fast.selector j k i = Fast.selector b k a ∧ Fast.selector i k j = Fast.selector a k b
      from ⟨h.1,h.2.1,h.2.2.1, fun k => (h.2.2.2 k).symm⟩)

theorem root {i j k a b c : Label} (e : Edge i j a b) (f : Edge i k a c)
    (u v w x y : Entry) :
    Fast.packedRoot i j k u v w x y = Fast.packedRoot a b c u v w x y :=
  have ej (l : Fin 6) := (e.2.2.2 l).1
  have ek (l : Fin 6) := (f.2.2.2 l).1
  by simp only [Fast.packedRoot,Fast.partialCross,Fast.gramTerm,Fast.vectorAt,ej,ek]

theorem same_pass {i j k a b c : Label} (h : Same i j k a b c) :
    Fast.pass i j k = Fast.pass a b c :=
  let ⟨sq,tr,e₁,e₂,e₃,ij,ik,jk⟩ := h
  have et : Residual.tPowers i j k = Residual.tPowers a b c :=
    by unfold Residual.tPowers; rw [tr]
  by simp only [Fast.pass,Fast.difference,ij.eq,ik.eq,jk.eq,
       Fast.lhs,sharesAt,shareWord,e₁,e₂,e₃,root ij ik,root ij.swap jk,root ik.swap jk.swap,
       Fast.rhs,et,Residual.tripleRow,tr,sq]

end T22.Labelled.Fold
