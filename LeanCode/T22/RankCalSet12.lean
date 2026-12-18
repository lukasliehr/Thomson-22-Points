import T22.RankCalApproved
namespace T22.Price.Cal
set_option maxRecDepth 15000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem ver146 : Approved it146 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver216 : Approved it216 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver217 : Approved it217 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver218 : Approved it218 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver219 : Approved it219 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver220 : Approved it220 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver274 : Approved it274 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver275 : Approved it275 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver276 : Approved it276 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver277 : Approved it277 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver278 : Approved it278 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver279 : Approved it279 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver314 : Approved it314 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver315 : Approved it315 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver316 : Approved it316 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver317 : Approved it317 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver318 : Approved it318 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver319 : Approved it319 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver320 : Approved it320 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver336 : Approved it336 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver337 : Approved it337 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver338 : Approved it338 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver339 : Approved it339 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver340 : Approved it340 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

theorem checkPage12 (x : ℕ) : Approved (page12 x) :=
  (Approved.choose (Nat.blt x 29081) (Approved.choose (Nat.blt x 29011) (Approved.choose (Nat.blt x 28944) (Approved.choose (Nat.blt x 28942) ver146 (Approved.choose (Nat.blt x 28943) ver216 ver217)) (Approved.choose (Nat.blt x 28945) ver218 (Approved.choose (Nat.blt x 28946) ver219 ver220))) (Approved.choose (Nat.blt x 29014) (Approved.choose (Nat.blt x 29012) ver274 (Approved.choose (Nat.blt x 29013) ver275 ver276)) (Approved.choose (Nat.blt x 29015) ver277 (Approved.choose (Nat.blt x 29016) ver278 ver279)))) (Approved.choose (Nat.blt x 29087) (Approved.choose (Nat.blt x 29084) (Approved.choose (Nat.blt x 29082) ver314 (Approved.choose (Nat.blt x 29083) ver315 ver316)) (Approved.choose (Nat.blt x 29085) ver317 (Approved.choose (Nat.blt x 29086) ver318 ver319))) (Approved.choose (Nat.blt x 29154) (Approved.choose (Nat.blt x 29152) ver320 (Approved.choose (Nat.blt x 29153) ver336 ver337)) (Approved.choose (Nat.blt x 29155) ver338 (Approved.choose (Nat.blt x 29156) ver339 ver340)))))
end T22.Price.Cal
