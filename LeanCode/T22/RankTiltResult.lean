import T22.RankTiltSound

/-! Shifted rank certificate applied to a geometric state. -/
noncomputable section
namespace T22.Rank.Direct.Tilted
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




private theorem net_eq {r : Ticket} {l : ℕ} (hc : check r l = true) :
    ((revenue r l:ℝ)-charges)/2^38 =
      supportUnit * (-11953486753463) + pairs (paid r l) +
        Matrix.trace (Z r.factor) - 22/2 :=
  let ⟨hv,hx,hg,_,_⟩ := decode hc
  have he : revenue r l = income r l + Reverse.diag r*2^14 :=
    congrArg (Nat.add (income r l)) (Nat.shiftLeft_eq (Reverse.diag r) 14)
  have hq : charges = 11953486753463 + (231*Bank.offset + (22*Bin.biasZ*2^14+22*2^37)) :=
    by decide +kernel
  have hd : Reverse.diag r = Row.diag r := by
    simp only [Reverse.diag,Row.diag, addUp_eq]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun a => slot Row.stride a i.val) (Reverse.spread_eq hv i.isLt)
  by
    rw [charge_total _ hv hx hg,diagonal_total hv,he,hq,hd,Row.diag_eq hv hx]
    push_cast
    unfold supportUnit
    ring

theorem exclusion {g w : ℕ} (h : Envelope) (hc : accept g w = true)
    {Y : Config} (hy : State Y g) : False :=
  let r := ticket g w
  let l := Nat.land w (mask 44)
  have ht : check r l = true := hc
  let ⟨hv,_,_,_,he⟩ := decode ht
  have h₁ := strict (revenue r l) (first r.factor 0) (first r.factor 1) (cross r.factor) he
  have h₂ : Matrix.trace (M r.factor) ≤ 22 := (trace_M hv).trans_le h₁.1
  have h₃ := direct_bound hy.minimal.1 (support_bound h hy ht) h₂
  have h₄ := estimate (q := r.graph) hy l
  have h₅ := new_base.bound (show ceiling ≤ 18528753615/100000000 by norm_num [ceiling])
  have hp := h₁.2
  by
    rw [trace_MM hv, trace_M hv] at h₃
    simp only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] at h₅
    rw [net_eq ht] at hp
    linarith only [hp,h₃,h₄,h₅,hy.bound]

end T22.Rank.Direct.Tilted
