import T22.PriceCells
import T22.MomentSample

/-! Reuse the same matrix and averaging proof for the moment exclusions
between the six residual slice tests and the final nine families.
A ledger entry is a proposed coefficient budget. Its connection with
the actual polynomial identity is an explicit proof obligation. -/
noncomputable section
namespace T22.Price.Sums
open Finset

structure Budget where
  n : ℕ
  central : ℕ
  loss : ℕ

def Budget.accept (r : Budget) : Bool :=
  Nat.blt (Nat.add 1852875361500000000 r.loss) r.central

structure Fits (r : Budget) (s : Moment.Sheet) : Prop where
  base : (r.central:ℝ) ≤ 10^16*s.constant
  loss : 10^16 * ∑ i ∈ range r.n, |s.residual (i+1)| ≤ (r.loss:ℝ)

structure Realized (r : Budget) (s : Moment.Sheet) (Y : Config) : Prop where
  domains : ∀ k, Moment.Covered s.spans (Y ∘ s.samples.order k)
  axes : ∀ i ∈ range r.n, ∀ k, (s.terms (i+1)).event (Y ∘ s.samples.order k) →
    ∀ a ∈ (s.terms (i+1)).axes, a.Fits (Y ∘ s.samples.order k)
  localizers : ∀ k, ∀ B ∈ s.blocks, 0 ≤ B.weight (Y ∘ s.samples.order k)
  expansion : s.budget Y = s.constant +
    ∑ i ∈ range r.n, s.residual (i+1) * s.moment Y (i+1)

variable {Y : Config} {q : ℕ} {r : Budget} {s : Moment.Sheet}

theorem lower (hr : r.accept = true) (hs : Fits r s) (hc : Realized r s Y) :
    ceiling < s.budget Y :=
  have error : -(∑ i ∈ range r.n, |s.residual (i+1)|) ≤
      ∑ i ∈ range r.n, s.residual (i+1) * s.moment Y (i+1) :=
    calc
      _ = ∑ i ∈ range r.n, -|s.residual (i+1)| := (sum_neg_distrib _).symm
      _ ≤ _ := sum_le_sum fun i hi =>
        have h := s.samples.avg_abs _ fun k => (s.terms (i+1)).bound _ (hc.axes i hi k)
        have hm : |s.moment Y (i+1)| ≤ 1 := h
        (abs_le.mp <| (abs_mul _ _).trans_le
          (mul_le_of_le_one_right (abs_nonneg _) hm)).1
  have bound : 1852875361500000000 + (r.loss:ℝ) < r.central :=
    by exact_mod_cast (Nat.blt_eq.mp hr)
  by rw [ceiling,hc.expansion]; linarith only [hs.base,hs.loss,error,bound]

theorem exclusion (hr : r.accept = true) (hs : Fits r s) (ha : admissible Y)
    (hc : Realized r s Y) : ceiling < energy Y :=
  (lower hr hs hc).trans_le (s.samples.avg_le _ _ fun k =>
    have e : congruent (Y ∘ s.samples.order k) Y :=
      ⟨LinearIsometryEquiv.refl ℝ V, s.samples.order k, fun _ => rfl⟩
    have hu := admissible_congruent e ha
    have hm := Moment.price_lower hu (hc.domains k) s.degree
    (sub_le_self _ (Moment.charge_nonneg _ hu (hc.localizers k))).trans
      (hm.trans_eq (energy_congruent e)))

def Checked (r : Budget) (q : ℕ) (active : Config → Prop) : Prop :=
  ∃ s, Fits r s ∧
    ∀ Y, Census.State Y q → Compatible Y q → Fan Y q → ¬Census.Full Y q →
      active Y → Realized r s Y

theorem checked_excludes {P : Config → Prop} (hr : r.accept = true) (h : Checked r q P)
    (hy : Census.State Y q) (hb : Compatible Y q) (hf : Fan Y q)
    (hn : ¬Census.Full Y q) (active : P Y) : ceiling < energy Y :=
  let ⟨_,ha,he⟩ := h
  exclusion hr ha hy.minimal.1 (he Y hy hb hf hn active)

end T22.Price.Sums
