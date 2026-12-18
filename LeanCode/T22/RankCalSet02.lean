import T22.RankCalApproved
namespace T22.Price.Cal
set_option maxRecDepth 15000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem ver55 : Approved it55 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver56 : Approved it56 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver57 : Approved it57 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver103 : Approved it103 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver104 : Approved it104 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver105 : Approved it105 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver106 : Approved it106 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver166 : Approved it166 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver167 : Approved it167 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver168 : Approved it168 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver169 : Approved it169 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver170 : Approved it170 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver5 : Approved it5 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver24 : Approved it24 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver25 : Approved it25 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver58 : Approved it58 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver59 : Approved it59 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver60 : Approved it60 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver107 : Approved it107 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver108 : Approved it108 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver109 : Approved it109 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver110 : Approved it110 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver171 : Approved it171 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver172 : Approved it172 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

theorem checkPage2 (x : ℕ) : Approved (page2 x) :=
  (Approved.choose (Nat.blt x 4100) (Approved.choose (Nat.blt x 3277) (Approved.choose (Nat.blt x 3274) (Approved.choose (Nat.blt x 3208) ver55 (Approved.choose (Nat.blt x 3209) ver56 ver57)) (Approved.choose (Nat.blt x 3275) ver103 (Approved.choose (Nat.blt x 3276) ver104 ver105))) (Approved.choose (Nat.blt x 3344) (Approved.choose (Nat.blt x 3342) ver106 (Approved.choose (Nat.blt x 3343) ver166 ver167)) (Approved.choose (Nat.blt x 3345) ver168 (Approved.choose (Nat.blt x 3346) ver169 ver170)))) (Approved.choose (Nat.blt x 4298) (Approved.choose (Nat.blt x 4231) (Approved.choose (Nat.blt x 4165) ver5 (Approved.choose (Nat.blt x 4166) ver24 ver25)) (Approved.choose (Nat.blt x 4232) ver58 (Approved.choose (Nat.blt x 4233) ver59 ver60))) (Approved.choose (Nat.blt x 4301) (Approved.choose (Nat.blt x 4299) ver107 (Approved.choose (Nat.blt x 4300) ver108 ver109)) (Approved.choose (Nat.blt x 4366) ver110 (Approved.choose (Nat.blt x 4367) ver171 ver172)))))
end T22.Price.Cal
