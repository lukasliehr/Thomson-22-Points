import T22.RankTicketKernel
import T22.RankFour

/-! Exact second-pass trace correction, allowing a certified extra amount
from the stars. -/
noncomputable section
namespace T22.Rank.Direct.Second
open CAP Fast Census
private theorem strict (p a b d : ℕ) (h : margin p a b d = true) :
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



private theorem net_eq {r : Ticket} {m : Mode} {bonus : ℕ}
    (hc : check m r bonus = true) :
    (((revenue m r+bonus:ℕ):ℝ)-charges)/2^38 =
      supportUnit * (-4592655436857) + pairs (paid m r) + bonus/2^38 +
        Matrix.trace (Z r.factor) - 22/2 :=
  let ⟨hv,hx,hg,_⟩ := decode _ hc
  have he : revenue m r = income m r + Row.diag r*2^14 :=
    congrArg (Nat.add (income m r)) (Nat.shiftLeft_eq (Row.diag r) 14)
  have hq : charges = 4592655436857 + (231*Bank.offset + (22*Bin.biasZ*2^14+22*2^37)) :=
    by decide +kernel
  by
    rw [charge_total _ hv hx hg,diagonal_total hv,he,hq,Row.diag_eq hv hx]
    push_cast
    unfold supportUnit
    ring

theorem eliminate {r : Ticket} {m : Mode} {bonus : ℕ} {Y : Config}
    (hc : check m r bonus = true) (hy : State Y r.graph)
    {cost : Pairs} (hl : supports Y (Z r.factor) (scaled 292 r.graph Y) cost)
    (hg : pairs (paid m r) + bonus/2^38 ≤ pairs cost) : False :=
  let ⟨hv,_,_,he⟩ := decode _ hc
  have h₁ := strict (revenue m r + bonus) (first r.factor 0) (first r.factor 1) (cross r.factor) he
  have h₂ : Matrix.trace (M r.factor) ≤ 22 := (trace_M hv).trans_le h₁.1
  have h₃ := direct_bound hy.minimal.1 hl h₂
  have h₄ := Aug.estimate hy.minimal.1 (rank_spectral hy ceiling)
  have h₅ := second_base.bound (show ceiling ≤ 18528753615/100000000 by norm_num [ceiling])
  have hp := h₁.2
  by
    rw [trace_MM hv, trace_M hv] at h₃
    simp only [show pairs (scaled 292 r.graph Y) = (292:ℝ)*pairs (Aug.price r.graph Y) from
        (pairs_scale (↑(292:ℕ)) (Aug.price r.graph Y)).trans (by norm_num), Int.cast_neg,
        Int.cast_ofNat, Nat.cast_ofNat, net_eq hc] at h₃ h₅ hp
    linarith only [hp,h₃,h₄,h₅,hg,hy.bound]

end T22.Rank.Direct.Second
