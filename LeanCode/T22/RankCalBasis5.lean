import T22.RankCalBase
noncomputable section
namespace T22.Price.Cal
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

theorem accurate35 : Accurate 35 :=
  have hn : Coeff.narrow basis35 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis35.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate36 : Accurate 36 :=
  have hn : Coeff.narrow basis36 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis36.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate37 : Accurate 37 :=
  have hn : Coeff.narrow basis37 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis37.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate38 : Accurate 38 :=
  have hn : Coeff.narrow basis38 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis38.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate39 : Accurate 39 :=
  have hn : Coeff.narrow basis39 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis39.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate40 : Accurate 40 :=
  have hn : Coeff.narrow basis40 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis40.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate41 : Accurate 41 :=
  have hn : Coeff.narrow basis41 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis41.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩
end T22.Price.Cal
