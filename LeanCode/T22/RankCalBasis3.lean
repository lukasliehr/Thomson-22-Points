import T22.RankCalBase
noncomputable section
namespace T22.Price.Cal
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

theorem accurate21 : Accurate 21 :=
  have hn : Coeff.narrow basis21 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis21.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate22 : Accurate 22 :=
  have hn : Coeff.narrow basis22 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis22.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate23 : Accurate 23 :=
  have hn : Coeff.narrow basis23 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis23.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate24 : Accurate 24 :=
  have hn : Coeff.narrow basis24 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis24.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate25 : Accurate 25 :=
  have hn : Coeff.narrow basis25 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis25.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate26 : Accurate 26 :=
  have hn : Coeff.narrow basis26 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis26.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate27 : Accurate 27 :=
  have hn : Coeff.narrow basis27 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis27.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩
end T22.Price.Cal
