import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic

open scoped BigOperators Classical RealInnerProductSpace

noncomputable section
namespace T22

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Config := Fin 22 → V

def admissible := fun X : Config =>
      Function.Injective X ∧ ∀ i, ‖X i‖ = 1
def energy := fun X : Config =>
      ∑ i : Fin 22, ∑ j : Fin 22, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)
def P := fun s : ℝ =>
      let u := (Real.sqrt (2 + s ^ 2))⁻¹
      let v := (Real.sqrt 3)⁻¹
      let w := s * u
      (![!₂[1,0,0], !₂[-u,w,u], !₂[u,-u,w], !₂[-1,0,0],
         !₂[-u,-w,-u], !₂[v,-v,-v], !₂[0,1,0], !₂[0,0,-1],
         !₂[-v,v,-v], !₂[w,u,-u], !₂[w,-u,u], !₂[0,-1,0],
         !₂[u,-w,u], !₂[v,v,v], !₂[-u,u,w], !₂[u,w,-u],
         !₂[-u,-u,-w], !₂[0,0,1], !₂[-w,-u,-u], !₂[u,u,-w],
         !₂[-v,-v,v], !₂[-w,u,u]] : Fin 22 → EuclideanSpace ℝ (Fin 3))
def F := fun s : ℝ => energy (P s)
def critical := fun s : ℝ =>
      s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000) ∧ HasDerivAt F 0 s
def s₀ : ℝ :=
      19970166517668889656583961676107747066314733193793134955752198586582869743740721547002023751808879762531 / 10^104
def E₀ : ℝ :=
      1852875361493075820439972069804450494360170581386917387900206671648622005129454133833821554599740780225 / 10^100

def congruent (X Y : Config) : Prop := ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 22)), ∀ i, X i = R (Y (σ i))

def faces (s : ℝ) := (Finset.univ : Finset (Fin 22)).powerset.filter fun S =>
         S.Nonempty ∧ ∃ (v : V) (b : ℝ), v ≠ 0 ∧
           (∀ i, ⟪v, P s i⟫ ≤ b) ∧ (∀ i, i ∈ S ↔ ⟪v, P s i⟫ = b)

end T22
