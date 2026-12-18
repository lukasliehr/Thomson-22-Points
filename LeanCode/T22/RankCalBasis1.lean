import T22.RankCalBase
noncomputable section
namespace T22.Price.Cal
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

theorem accurate7 : Accurate 7 :=
  have hn : Coeff.narrow basis7 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis7.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate8 : Accurate 8 :=
  have hn : Coeff.narrow basis8 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis8.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate9 : Accurate 9 :=
  have hn : Coeff.narrow basis9 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis9.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate10 : Accurate 10 :=
  have hn : Coeff.narrow basis10 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis10.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate11 : Accurate 11 :=
  have hn : Coeff.narrow basis11 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis11.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate12 : Accurate 12 :=
  have hn : Coeff.narrow basis12 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis12.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate13 : Accurate 13 :=
  have hn : Coeff.narrow basis13 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis13.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩
end T22.Price.Cal
