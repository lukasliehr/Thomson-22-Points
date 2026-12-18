import T22.RankCalBase
noncomputable section
namespace T22.Price.Cal
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

theorem accurate42 : Accurate 42 :=
  have hn : Coeff.narrow basis42 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis42.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate43 : Accurate 43 :=
  have hn : Coeff.narrow basis43 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis43.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate44 : Accurate 44 :=
  have hn : Coeff.narrow basis44 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis44.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate45 : Accurate 45 :=
  have hn : Coeff.narrow basis45 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis45.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate46 : Accurate 46 :=
  have hn : Coeff.narrow basis46 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis46.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate47 : Accurate 47 :=
  have hn : Coeff.narrow basis47 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis47.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate48 : Accurate 48 :=
  have hn : Coeff.narrow basis48 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis48.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩
end T22.Price.Cal
