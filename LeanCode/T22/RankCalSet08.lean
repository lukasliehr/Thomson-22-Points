import T22.RankCalApproved
namespace T22.Price.Cal
set_option maxRecDepth 15000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem ver78 : Approved it78 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver131 : Approved it131 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver132 : Approved it132 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver133 : Approved it133 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver134 : Approved it134 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver201 : Approved it201 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver202 : Approved it202 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver203 : Approved it203 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver204 : Approved it204 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver205 : Approved it205 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver256 : Approved it256 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver257 : Approved it257 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver258 : Approved it258 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver259 : Approved it259 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver260 : Approved it260 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver261 : Approved it261 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver293 : Approved it293 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver294 : Approved it294 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver295 : Approved it295 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver296 : Approved it296 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver297 : Approved it297 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver298 : Approved it298 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver299 : Approved it299 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

private theorem ver12 : Approved it12 :=
  ⟨by unfold Rank.Scalar.Kind.valid; decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

theorem checkPage8 (x : ℕ) : Approved (page8 x) :=
  (Approved.choose (Nat.blt x 19797) (Approved.choose (Nat.blt x 19727) (Approved.choose (Nat.blt x 19660) (Approved.choose (Nat.blt x 19658) ver78 (Approved.choose (Nat.blt x 19659) ver131 ver132)) (Approved.choose (Nat.blt x 19661) ver133 (Approved.choose (Nat.blt x 19726) ver134 ver201))) (Approved.choose (Nat.blt x 19730) (Approved.choose (Nat.blt x 19728) ver202 (Approved.choose (Nat.blt x 19729) ver203 ver204)) (Approved.choose (Nat.blt x 19795) ver205 (Approved.choose (Nat.blt x 19796) ver256 ver257)))) (Approved.choose (Nat.blt x 19867) (Approved.choose (Nat.blt x 19800) (Approved.choose (Nat.blt x 19798) ver258 (Approved.choose (Nat.blt x 19799) ver259 ver260)) (Approved.choose (Nat.blt x 19865) ver261 (Approved.choose (Nat.blt x 19866) ver293 ver294))) (Approved.choose (Nat.blt x 19870) (Approved.choose (Nat.blt x 19868) ver295 (Approved.choose (Nat.blt x 19869) ver296 ver297)) (Approved.choose (Nat.blt x 19871) ver298 (Approved.choose (Nat.blt x 20484) ver299 ver12)))))
end T22.Price.Cal
