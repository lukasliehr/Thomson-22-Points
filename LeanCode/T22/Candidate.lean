import T22.Param
import T22.Symmetry
import T22.Faces
import T22.FaceNarrow
import T22.LocalStationary

/-! The part of the statement that does not require analysing competing
minimizers. All the decimal endpoints are those of the original statement. -/
noncomputable section
namespace T22

def ceiling : ℝ := 185.28753615

structure Candidate (s : ℝ) : Prop where
  crit : critical s
  unique : ∀ t : ℝ, critical t → t = s
  lo : s₀ < s
  hi : s < s₀ + 1 / 10^104
  low : E₀ < F s
  high : F s < E₀ + 1 / 10^100
  valid : admissible (P s)
  force : Stationary (P s)
  group : Nat.card {g : V ≃ₗᵢ[ℝ] V | Set.range (g ∘ P s) = Set.range (P s)} = 24
  polytope : ((faces s).filter fun S => S.card = 2).card = 60 ∧
    ((faces s).filter fun S => S.card = 3).card = 40 ∧ ∀ S ∈ faces s, S.card ≤ 3

theorem candidate : ∃ s, Candidate s :=
  let ⟨s,hs,hu,hl,hr,he,hf⟩ := parameter energy_formula
  have ha := admissible_P hs.1
  ⟨s, hs, hu, hl, hr, he, hf, ha, Local.stationary_P hs ha,
    card_symmetries hs.1, face_counts hs.1 ha.2⟩

theorem Candidate.sublevel {s : ℝ} (hs : Candidate s) : F s < ceiling :=
  hs.high.trans (by norm_num [E₀, ceiling])

theorem Candidate.narrow {s : ℝ} (hs : Candidate s) :
    s ∈ Set.Icc s₀ (s₀ + 1 / 10^104) := ⟨hs.lo.le,hs.hi.le⟩

def Optimal (s : ℝ) : Prop :=
  ∀ X : Config, admissible X →
    F s ≤ energy X ∧
    (energy X = F s ↔ ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 22)),
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧ ∀ i, X i = R (P s (σ i)))

/-- Reduce the inequality and both directions of equality to a statement
about attained minima. No cutoff is imposed on the competitors. -/
theorem optimal_of_minimizers {s : ℝ} (hs : Candidate s)
    (classify : ∀ Y, minimizes Y → congruent Y (P s)) : Optimal s :=
  let ⟨Z,hz⟩ := exists_minimizer (P s) hs.valid
  have e : energy Z = F s := energy_congruent (classify Z hz)
  fun X hx => ⟨e.symm.trans_le (hz.2 X hx), Iff.intro
    (fun h =>
      have hm : minimizes X := ⟨hx,fun Y hy => (h.trans e.symm).trans_le (hz.2 Y hy)⟩
      let ⟨R,σ,hh⟩ := classify X hm
      correct_det R σ hh)
    (fun ⟨R,σ,_,h⟩ => energy_congruent (Y := X) (Z := P s) ⟨R,σ,h⟩)⟩

end T22
