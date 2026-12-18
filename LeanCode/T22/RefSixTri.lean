import T22.RefSixTriangle

/-! Position and second-compound forms. The jth block has at most
7*(j+1) active columns, allowing triangular factors to be truncated
without reading the rest. -/
noncomputable section
namespace T22.Six
open MvPolynomial
open scoped RealInnerProductSpace

def positionTri (g : Kernel) (w e : ℕ) (a : Fin 4 → ℕ → ℕ) : Entry := Tri.matrix g w e a
def cmpdTri (g : Kernel) (w e : ℕ) (a : Fin 6 → ℕ → ℕ) : Entry := Tri.matrix (compound g) w e a

theorem positionTri_correct {g : Kernel} {x : Vector6} {X : Moment.Quad}
    (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = ⟪X i,X j⟫)
    (w e : ℕ) (hw : 1 ≤ w) (hu : w ≤ 480) (a : Fin 4 → ℕ → ℕ) :
    ∃ p : Poly, Models params (positionTri g w e a) p ∧ 0 ≤ eval x p :=
  Tri.matrix_correct hg (Moment.positive_position X)
    (fun _ _ => real_inner_comm _ _) w e hw hu a

theorem cmpdTri_correct {g : Kernel} {x : Vector6} {X : Moment.Quad}
    (hg : ∀ i j, ∃ p : Poly, Models params (g i j) p ∧ eval x p = ⟪X i,X j⟫)
    (w e : ℕ) (hw : 1 ≤ w) (hu : w ≤ 480) (a : Fin 6 → ℕ → ℕ) :
    ∃ p : Poly, Models params (cmpdTri g w e a) p ∧ 0 ≤ eval x p :=
  Tri.matrix_correct (g := compound g)
    (fun i j =>
      let u := edge i
      let v := edge j
      let ⟨_,h₁,e₁⟩ := hg u.1 v.1
      let ⟨_,h₂,e₂⟩ := hg u.2 v.2
      let ⟨_,h₃,e₃⟩ := hg u.1 v.2
      let ⟨_,h₄,e₄⟩ := hg u.2 v.1
      ⟨_,(h₁.times h₂).minus (h₃.times h₄),by rw [map_sub,map_mul,map_mul,e₁,e₂,e₃,e₄]⟩)
    (Moment.positive_compound (fun i => X (edge i).1) (fun i => X (edge i).2))
    (fun i j => by simp only [real_inner_comm,mul_comm]) w e hw hu a

end T22.Six
