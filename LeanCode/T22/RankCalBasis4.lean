import T22.RankCalBase
noncomputable section
namespace T22.Price.Cal
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

theorem accurate28 : Accurate 28 :=
  have hn : Coeff.narrow basis28 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis28.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate29 : Accurate 29 :=
  have hn : Coeff.narrow basis29 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis29.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate30 : Accurate 30 :=
  have hn : Coeff.narrow basis30 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis30.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate31 : Accurate 31 :=
  have hn : Coeff.narrow basis31 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis31.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate32 : Accurate 32 :=
  have hn : Coeff.narrow basis32 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis32.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate33 : Accurate 33 :=
  have hn : Coeff.narrow basis33 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis33.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩

theorem accurate34 : Accurate 34 :=
  have hn : Coeff.narrow basis34 := by unfold Coeff.narrow; decide +kernel
  ⟨rfl,rfl,hn,by decide +kernel,Lanes.every_spec
    (show Lanes.every (fun i => fits (basis34.p i)) = true by decide +kernel),
    Coeff.good hn (by decide +kernel)⟩
end T22.Price.Cal
