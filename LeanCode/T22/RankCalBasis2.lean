import T22.RankCalBase
noncomputable section
namespace T22.Price.Cal
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

theorem accurate14 : Accurate 14 :=
  have hn : Coeff.narrow basis14 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis14.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate15 : Accurate 15 :=
  have hn : Coeff.narrow basis15 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis15.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate16 : Accurate 16 :=
  have hn : Coeff.narrow basis16 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis16.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate17 : Accurate 17 :=
  have hn : Coeff.narrow basis17 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis17.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate18 : Accurate 18 :=
  have hn : Coeff.narrow basis18 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis18.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate19 : Accurate 19 :=
  have hn : Coeff.narrow basis19 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis19.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate20 : Accurate 20 :=
  have hn : Coeff.narrow basis20 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis20.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩
end T22.Price.Cal
