import T22.Basic

noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace
def Frame (X : Config) : Prop :=
  ∀ z : V, 22/3 * ‖z‖^2 ≤ ∑ i, ⟪X i, z⟫^2

def Gauge (X d : Config) : Prop :=
  ∀ k l : Fin 3, ∑ i, d i k * X i l = ∑ i, d i l * X i k

end T22.Local
