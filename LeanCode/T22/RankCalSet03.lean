import T22.RankCalApproved
namespace T22.Price.Cal
set_option maxRecDepth 15000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem ver173 : Approved it173 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver174 : Approved it174 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver175 : Approved it175 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver6 : Approved it6 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver26 : Approved it26 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver27 : Approved it27 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver61 : Approved it61 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver62 : Approved it62 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver63 : Approved it63 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver111 : Approved it111 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver112 : Approved it112 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver113 : Approved it113 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver114 : Approved it114 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver176 : Approved it176 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver177 : Approved it177 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver178 : Approved it178 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver179 : Approved it179 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver180 : Approved it180 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver226 : Approved it226 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver227 : Approved it227 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver228 : Approved it228 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver229 : Approved it229 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver230 : Approved it230 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver231 : Approved it231 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

theorem checkPage3 (x : ℕ) : Approved (page3 x) :=
  (Approved.choose (Nat.blt x 9421) (Approved.choose (Nat.blt x 9351) (Approved.choose (Nat.blt x 9220) (Approved.choose (Nat.blt x 4369) ver173 (Approved.choose (Nat.blt x 4370) ver174 ver175)) (Approved.choose (Nat.blt x 9285) ver6 (Approved.choose (Nat.blt x 9286) ver26 ver27))) (Approved.choose (Nat.blt x 9418) (Approved.choose (Nat.blt x 9352) ver61 (Approved.choose (Nat.blt x 9353) ver62 ver63)) (Approved.choose (Nat.blt x 9419) ver111 (Approved.choose (Nat.blt x 9420) ver112 ver113)))) (Approved.choose (Nat.blt x 9555) (Approved.choose (Nat.blt x 9488) (Approved.choose (Nat.blt x 9486) ver114 (Approved.choose (Nat.blt x 9487) ver176 ver177)) (Approved.choose (Nat.blt x 9489) ver178 (Approved.choose (Nat.blt x 9490) ver179 ver180))) (Approved.choose (Nat.blt x 9558) (Approved.choose (Nat.blt x 9556) ver226 (Approved.choose (Nat.blt x 9557) ver227 ver228)) (Approved.choose (Nat.blt x 9559) ver229 (Approved.choose (Nat.blt x 9560) ver230 ver231)))))
end T22.Price.Cal
