import T22.FaceBounds
noncomputable section
open scoped RealInnerProductSpace
namespace T22.Reference

def Domain (Y : Config) : Prop :=
  ∀ i j, i < j →
    (Face.edge i j = true → 0.475 ≤ ⟪Y i,Y j⟫ ∧ ⟪Y i,Y j⟫ ≤ 0.795) ∧
    (Face.edge i j = false → ⟪Y i,Y j⟫ ≤ 0.475) ∧
    ((¬ ∃ k, Face.edge i k = true ∧ Face.edge j k = true) →
      Face.edge i j = false → ⟪Y i,Y j⟫ ≤ 0.115)

end T22.Reference
