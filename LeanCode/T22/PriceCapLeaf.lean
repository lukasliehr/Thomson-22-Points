import T22.PriceCap

/-! With at most ten inserted ends and at most three exceptional
contact degrees, a parent cell can sometimes use a child price. All
the masks, prices and tensors must pass on the parent history itself. -/
noncomputable section
namespace T22.Price.Chart.Cap
open Forest Rank.Labels CAP CAP.Enum
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000

def amount (d : Detail) :=
  d.amount + 2^27*((d.input.base.A:ℤ)+d.input.base.C)

def test (q : ℕ) (L : Limits) (d : Detail) (a : ℕ) :=
  symmetricTest L && JetPay.valid q L d.input &&
    JetPay.stars q L d.input.base a &&
    decide (18528753615*2^56 < 100000000*amount d)

variable {q a : ℕ} {L : Limits} {d : Detail} {D : Cell} {Y : Config}

theorem budget (h : 18528753615*2^56 < 100000000*amount d) :
    ceiling < d.plan.budget + 2*(d.plan.sheet.prices.A+d.plan.sheet.prices.C) :=
  have e : 18528753615*(2:ℝ)^56 < 100000000*amount d := by exact_mod_cast h
  have x : d.plan.sheet.prices.A = ((d.input.base.A:ℕ):ℝ)/2^30 :=
    by change (((d.input.base.A:ℕ):ℤ):ℝ)/2^30 = _; rw [Int.cast_natCast]
  have y : d.plan.sheet.prices.C = ((d.input.base.C:ℕ):ℝ)/2^30 :=
    by change (((d.input.base.C:ℕ):ℤ):ℝ)/2^30 = _; rw [Int.cast_natCast]
  by
    simp only [amount,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] at e
    rw [x,y,ceiling]
    linarith only [e,Detail.amount_le d]

theorem angles (ho : Outer.valid q L d.input = true)
    (h : JetGrid.Passed q L d 0 22) : accepts q L d = true :=
  have t : allPairs (JetGrid.grouped q L d) = true :=
    (allBelow_iff _ _).mpr fun n hn => h n (Nat.zero_le _) hn
  completed (Outer.graph ho) (Group.complete
    (fun j _ _ => Group.allv (JetGrid.pair_ok t (JetGrid.marked ho t) (vertex j))))

theorem receipt {P : History} {xs : List Deduction} {t : Detail × ℕ}
    (hm : History.validates q L xs P = true) (hp : test q L t.1 t.2 = true)
    (ha : JetGrid.Passed q L t.1 0 22) : Defeat q P := by
  let d := t.1
  obtain ⟨u,f⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨v,hv⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨hs,ho⟩ := Bool.and_eq_true_iff.mp v
  have hq := (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ho).1).1).1).trans_eq (Nat.one_shiftLeft _)
  have h₀ : Outer.valid q L d.input = true := (JetPay.valid_eq hq L _).symm.trans ho
  have h₁ := JetPay.stars_ok hq hv
  have h₂ : Positive d.plan.sheet.prices := by
    change Positive (Replay.record d.input.base).sheet.prices
    simp only [Record.sheet,Replay.record]
    constructor <;> positivity
  intro D hd Y w h
  have hc := History.closure hq hd xs hm
  have hg := Cell.within w.s w.c w.weak h
  have hf := triangle hc (symmetric_ok hs) (angles h₀ ha)
  have st := Stars.star_check hq hc h₁ _ hg
  have he : SingleLower d.plan q Y :=
    fun i j lt e => Outer.single hc h₀ (fun i => d.α i / 2^30) (fun i j => d.β i j / 2^30)
      d.transfer _ hg i j lt e _ (h.2 i j) (fit_actual w.s w.c _ _ lt.ne)
  exact (budget (d := d) (of_decide_eq_true f)).trans_le (floor w h₂ st
    ⟨Outer.corners h₀,d.beta_pos⟩ (triangles w h hf) he)

end T22.Price.Chart.Cap
#print axioms T22.Price.Chart.Cap.receipt
