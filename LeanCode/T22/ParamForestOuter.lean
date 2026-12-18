import T22.ParamForestRange

/-! Single-pair and coupling estimates in a restricted chart cell. -/
noncomputable section
namespace T22.Price.Chart.Forest.Outer
open CAP Rank Rank.Labels Replay Strong
open Rank.Star (Marking)
open Nonedge (Input)
set_option maxHeartbeats 1500000

variable {q : ℕ} {L : Limits} {n : Input} {D : Cell} {W : Marking} {i j : Label}
variable {t : ℝ}

theorem fr (h : valid q L n = true) (e : i < j) (he : edge q i j = true) :
    n.atFst i j < n.atSnd i j ∧ face q i j (n.atFst i j) = true ∧
      face q i j (n.atSnd i j) = true ∧ edge q (n.atFst i j) (n.atSnd i j) = false ∧
      Input.normOK n.a n.na i j = true ∧ Input.normOK n.b n.nb i j = true := by
  have hb := checked h e
  simp only [pair,he,if_true,Input.frame,Bool.and_eq_true,Bool.not_eq_true',Nat.blt_eq] at hb
  exact ⟨hb.1.1.1.1.1,hb.1.1.1.1.2,hb.1.1.1.2,hb.1.1.2,hb.1.2,hb.2⟩

theorem corners (h : valid q L n = true) (i j : Label) (e : i < j) (he : edge q i j = true) :
    n.atFst i j < n.atSnd i j ∧ face q i j (n.atFst i j) = true ∧
      face q i j (n.atSnd i j) = true ∧ edge q (n.atFst i j) (n.atSnd i j) = false :=
  let ⟨a,b,c,d,_⟩ := fr h e he
  ⟨a,b,c,d⟩

theorem norms (h : valid q L n = true) (α : Label → ℝ) (β : Pairs) (τ : Nonedge.Transfer) :
    let p := n.plan α β τ
    ∀ i j, i < j → edge q i j = false →
    Nonedge.routedNorm p.a q p i j ≤ 2*n.table.A i j / 2^30 ∧
    Nonedge.routedNorm p.b q p i j ≤ 2*n.table.B i j / 2^30 := by
  have hh := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  have ha := (Bool.and_eq_true_iff.mp hh.1).2
  have hb := hh.2
  refine Nonedge.routes_of_int (p := n.plan α β τ) (T := n.table)
    (u := Input.coord n.a) (v := Input.coord n.b) (a := Input.normAt n.na) (b := Input.normAt n.nb)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ e he => Input.norm_sound (fr h e he).2.2.2.2.1)
    (fun _ _ e he => Input.norm_sound (fr h e he).2.2.2.2.2) ?_ ?_
  · intro i j _ _
    rw [Input.route_eq,Nat.beq_eq.mp ha]
    exact le_rfl
  · intro i j _ _
    rw [Input.route_eq,Nat.beq_eq.mp hb]
    exact le_rfl

theorem cost (hc : L.covers q D) (hw : D.PossibleIn q W) (h : valid q L n = true)
    (e : i < j) (he : edge q i j = false) (ht : t ∈ D.band i j) (hf : fits q W i j t) :
    ((record n.base).cost i j (select q W i j):ℝ)/2^56 +
      (n.table.A i j * Chart.plus t + n.table.B i j * Chart.minus t)/2^30 ≤
      (Chart.minus t)⁻¹ - 2 * kernel (record n.base).sheet i j t / 2^30 := by
  have hv := (hw.1.simple i j e).1
  have hx := applied hc hw h e he
  change t ∈ Set.Icc (select q W i j).lower (select q W i j).upper at hf
  unfold row at hx
  split at hx
  · have hm := Input.stage_ok hx
    rw [get_eq] at hm
    exact Nonedge.local_bound hv hm hf
  · rw [get_eq] at hx
    obtain ⟨hl,hu⟩ := (hc W hw).2.2 i j e.ne t ht hf
    simp only [limit,he,Bool.false_eq_true,if_false] at hl hu
    have hp := Nonedge.valid_products hf
    refine Clip.bound hv hx hf ?_ ?_
    · rcases hl with hl|hl
      · rw [hl,Nat.cast_zero]
        linarith only [hp.1]
      · linarith only [hl]
    · rcases hu with hu|hu
      · rw [hu,Nat.cast_ofNat]
        linarith only [hp.2]
      · linarith only [hu]

theorem selected_rebate (hw : Possible q W) (p : Prices) (i j : Label) :
    correction p i j (select q W i j) = rebate q W p i j := by
  by_cases e : j ∈ W i <;>
    simp [correction,select,rebate,Price.directed,← hw.symmetric i j,e]

theorem single (hc : L.covers q D) (h : valid q L n = true)
    (α : Label → ℝ) (β : Pairs) (τ : Nonedge.Transfer) (W : Marking) (hw : D.PossibleIn q W)
    (i j : Label) (e : i < j) (he : edge q i j = false) (t : ℝ)
    (ht : t ∈ D.band i j) (hf : fits q W i j t) :
    let p := n.plan α β τ
    p.subsidy q i j t ≤ 2 * (chargeAt p i j t - rebate q W p.sheet.prices i j - p.sheet.pairLo i j) := by
  have hm := cost hc hw h e he ht hf
  rw [← Price.cost_scaled,selected_rebate hw.1] at hm
  have hn := norms h α β τ i j e he
  have hu := mul_le_mul_of_nonneg_left hn.1 (show 0 ≤ Chart.plus t from Real.sqrt_nonneg _)
  have hv := mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ Chart.minus t from Real.sqrt_nonneg _)
  dsimp only
  rw [Nonedge.subsidy_eq,chargeAt]
  simp only [Input.plan] at hu hv ⊢
  linarith only [hm,hu,hv]

end T22.Price.Chart.Forest.Outer
#print axioms T22.Price.Chart.Forest.Outer.single
