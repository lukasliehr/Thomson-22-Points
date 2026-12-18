import T22.DirectIncome

/-! The strict lower bound after the two-column trace correction. -/
noncomputable section
namespace T22.Rank.Direct
open CAP Fast
private theorem strict (p a b d : ℕ) (h : enough p a b d = true) :
    ((a : ℝ)+b) / 2^24 ≤ 22 ∧
      0 < ((p:ℝ)-charges)/2^38 - ((a:ℝ)^2+(b:ℝ)^2+2*(d:ℝ)^2)/2^48/2 +
        (22 - ((a : ℝ)+b)/2^24)^2/6 :=
  have hh : a + b ≤ target ∧
      6144*charges + 3*(a*a+b*b+2*(d*d)) <
        6144*p+(target-(a+b))*(target-(a+b)) :=
    let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    ⟨Nat.le_of_ble_eq_true h1,Nat.blt_eq.mp h2⟩
  have he : (target:ℝ) = 22*2^24 := by norm_num [show target = 22*2^24 by decide]
  have h1 := (Nat.cast_le (α := ℝ)).mpr hh.1
  have h2 := (Nat.cast_lt (α := ℝ)).mpr hh.2
  by
    simp only [Nat.cast_sub hh.1,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,he] at h1 h2
    exact ⟨by linarith only [h1],by linarith only [h2]⟩


private theorem net_eq {r : Ticket} (hv : valid r.factor = true) :
    ((revenue r : ℝ)-charges)/2^38 =
      supportUnit * (-3932068011008) + pairs (charged r) + Matrix.trace (Z r.factor) - 22/2 := by
  rw [charge_total,diagonal_total hv]
  have he : revenue r = prices r + diagonal r.factor*2^14 :=
    congrArg (Nat.add (prices r)) (Nat.shiftLeft_eq (diagonal r.factor) 14)
  have hg : charges = 3932068011008 + (231*Bank.offset + (22*Bin.biasZ*2^14+22*2^37)) :=
    by decide +kernel
  rw [he,hg]
  push_cast
  unfold supportUnit
  ring

/-- One valid factor record excludes the entire domain of the graph,
for every legal marking. The energy comparison uses the same shared
coefficient and interval tests for every graph. -/
theorem exclusion {r : Ticket} (hc : test r = true) (hl : Envelope)
    {Y : Config} (hy : admissible Y) (hs : Stationary Y) (hm : Mesh Y r.graph)
    (ht : TripleSum.Four r.graph Y) :
    (18528753615 : ℝ) / 100000000 < energy Y :=
  let ⟨hv,he⟩ := Bool.and_eq_true_iff.mp hc
  have h₁ := strict (revenue r) (first r.factor 0) (first r.factor 1) (cross r.factor) he
  have h₂ : Matrix.trace (M r.factor) ≤ 22 := (trace_M hv).trans_le h₁.1
  have h₃ := direct_bound hy (supports_ticket hl hv hy hm) h₂
  have h₄ := Aug.estimate hy (TripleSum.spectral hy hs hm.toValidCounts ht (18528753615/100000000))
  have h₅ := first_base.bound (le_refl (18528753615/100000000))
  have hp := h₁.2
  by
    rw [trace_MM hv, trace_M hv] at h₃
    simp only [show pairs (scaled 250 r.graph Y) = (250:ℝ)*pairs (Aug.price r.graph Y) from
        (pairs_scale (↑(250:ℕ)) (Aug.price r.graph Y)).trans (by norm_num), Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, net_eq hv] at h₃ h₅ hp
    linarith only [hp,h₃,h₄,h₅]

end T22.Rank.Direct
