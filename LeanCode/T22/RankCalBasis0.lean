import T22.RankCalBase
noncomputable section
namespace T22.Price.Cal
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

theorem accurate0 : Accurate 0 :=
  have hn : Coeff.narrow basis0 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis0.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate1 : Accurate 1 :=
  have hn : Coeff.narrow basis1 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis1.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate2 : Accurate 2 :=
  have hn : Coeff.narrow basis2 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis2.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate3 : Accurate 3 :=
  have hn : Coeff.narrow basis3 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis3.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate4 : Accurate 4 :=
  have hn : Coeff.narrow basis4 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis4.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate5 : Accurate 5 :=
  have hn : Coeff.narrow basis5 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis5.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate6 : Accurate 6 :=
  have hn : Coeff.narrow basis6 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis6.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩
end T22.Price.Cal
