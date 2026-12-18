import T22.RankCalApproved
namespace T22.Price.Cal
set_option maxRecDepth 15000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem ver341 : Approved it341 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver342 : Approved it342 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver343 : Approved it343 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver15 : Approved it15 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver44 : Approved it44 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver45 : Approved it45 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver88 : Approved it88 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver89 : Approved it89 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver90 : Approved it90 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver147 : Approved it147 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver148 : Approved it148 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver149 : Approved it149 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver150 : Approved it150 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver221 : Approved it221 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver222 : Approved it222 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver223 : Approved it223 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver224 : Approved it224 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver225 : Approved it225 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver280 : Approved it280 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver281 : Approved it281 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver282 : Approved it282 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver283 : Approved it283 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver284 : Approved it284 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver285 : Approved it285 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

theorem checkPage13 (x : ℕ) : Approved (page13 x) :=
  (Approved.choose (Nat.blt x 37069) (Approved.choose (Nat.blt x 36999) (Approved.choose (Nat.blt x 36868) (Approved.choose (Nat.blt x 29158) ver341 (Approved.choose (Nat.blt x 29159) ver342 ver343)) (Approved.choose (Nat.blt x 36933) ver15 (Approved.choose (Nat.blt x 36934) ver44 ver45))) (Approved.choose (Nat.blt x 37066) (Approved.choose (Nat.blt x 37000) ver88 (Approved.choose (Nat.blt x 37001) ver89 ver90)) (Approved.choose (Nat.blt x 37067) ver147 (Approved.choose (Nat.blt x 37068) ver148 ver149)))) (Approved.choose (Nat.blt x 37203) (Approved.choose (Nat.blt x 37136) (Approved.choose (Nat.blt x 37134) ver150 (Approved.choose (Nat.blt x 37135) ver221 ver222)) (Approved.choose (Nat.blt x 37137) ver223 (Approved.choose (Nat.blt x 37138) ver224 ver225))) (Approved.choose (Nat.blt x 37206) (Approved.choose (Nat.blt x 37204) ver280 (Approved.choose (Nat.blt x 37205) ver281 ver282)) (Approved.choose (Nat.blt x 37207) ver283 (Approved.choose (Nat.blt x 37208) ver284 ver285)))))
end T22.Price.Cal
