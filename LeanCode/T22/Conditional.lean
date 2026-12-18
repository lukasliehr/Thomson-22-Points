import T22.Analytic

open scoped BigOperators Classical RealInnerProductSpace

/-- The exact showcase proposition given the itemized inputs in T22.Evidence. -/
theorem T22.ofInputs (p : T22.Census.Certificates) :
    let V := EuclideanSpace ℝ (Fin 3)
    let admissible := fun X : Fin 22 → V =>
      Function.Injective X ∧ ∀ i, ‖X i‖ = 1
    let energy := fun X : Fin 22 → V =>
      ∑ i : Fin 22, ∑ j : Fin 22, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)
    let P := fun s : ℝ =>
      let u := (Real.sqrt (2 + s ^ 2))⁻¹
      let v := (Real.sqrt 3)⁻¹
      let w := s * u
      (![!₂[1,0,0], !₂[-u,w,u], !₂[u,-u,w], !₂[-1,0,0],
         !₂[-u,-w,-u], !₂[v,-v,-v], !₂[0,1,0], !₂[0,0,-1],
         !₂[-v,v,-v], !₂[w,u,-u], !₂[w,-u,u], !₂[0,-1,0],
         !₂[u,-w,u], !₂[v,v,v], !₂[-u,u,w], !₂[u,w,-u],
         !₂[-u,-u,-w], !₂[0,0,1], !₂[-w,-u,-u], !₂[u,u,-w],
         !₂[-v,-v,v], !₂[-w,u,u]] : Fin 22 → EuclideanSpace ℝ (Fin 3))
    let F := fun s : ℝ => energy (P s)
    let critical := fun s : ℝ =>
      s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000) ∧ HasDerivAt F 0 s
    let s₀ : ℝ :=
      19970166517668889656583961676107747066314733193793134955752198586582869743740721547002023751808879762531 / 10^104
    let E₀ : ℝ :=
      1852875361493075820439972069804450494360170581386917387900206671648622005129454133833821554599740780225 / 10^100
    ∃ s : ℝ, critical s ∧ (∀ t : ℝ, critical t → t = s) ∧
      s₀ < s ∧ s < s₀ + 1 / 10^104 ∧ E₀ < F s ∧ F s < E₀ + 1 / 10^100 ∧
      admissible (P s) ∧
      (∀ X : Fin 22 → V, admissible X →
        F s ≤ energy X ∧
        (energy X = F s ↔ ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 22)),
          LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧ ∀ i, X i = R (P s (σ i)))) ∧
      Nat.card {g : V ≃ₗᵢ[ℝ] V | Set.range (g ∘ P s) = Set.range (P s)} = 24 ∧
      (let faces := (Finset.univ : Finset (Fin 22)).powerset.filter fun S =>
         S.Nonempty ∧ ∃ (v : V) (b : ℝ), v ≠ 0 ∧
           (∀ i, ⟪v, P s i⟫ ≤ b) ∧ (∀ i, i ∈ S ↔ ⟪v, P s i⟫ = b)
       (faces.filter fun S => S.card = 2).card = 60 ∧
       (faces.filter fun S => S.card = 3).card = 40 ∧
       ∀ S ∈ faces, S.card ≤ 3) :=
  let ⟨s,hs⟩ := T22.candidate
  ⟨s,hs.crit,hs.unique,hs.lo,hs.hi,hs.low,hs.high,hs.valid,p.optimal hs,hs.group,hs.polytope⟩
