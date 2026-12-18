import T22.MomentBlock
import T22.Marking

/-! A27. A nonempty list of simultaneous relabellings suffices.
Relabelling invariance concerns the energy only. We do not assume the
input configuration is fixed by a single nontrivial permutation.
The cut price is subtracted on the actual marking, before averaging. -/
open Finset
noncomputable section
namespace T22.Moment

structure Samples where
  n : ℕ
  pos : 0 < n
  order : Fin n → Equiv.Perm Vertex

def Samples.avg (s : Samples) (f : Fin s.n → ℝ) : ℝ := (∑ k, f k) / s.n

theorem Samples.avg_le (s : Samples) (f : Fin s.n → ℝ) (b : ℝ)
    (h : ∀ i, f i ≤ b) : s.avg f ≤ b :=
  have hp := Nat.cast_pos (α := ℝ) |>.mpr s.pos
  (div_le_iff₀ hp).mpr ((sum_le_sum (s := univ) (fun i _ => h i)).trans_eq
    (by simp [mul_comm]))

theorem Samples.avg_abs (s : Samples) (f : Fin s.n → ℝ) (h : ∀ i, |f i| ≤ 1) :
    |s.avg f| ≤ 1 :=
  calc
    _ = |∑ i, f i| / s.n := by rw [avg, abs_div, abs_of_nonneg (Nat.cast_nonneg s.n : 0 ≤ (s.n:ℝ))]
    _ ≤ (∑ i, |f i|) / s.n := div_le_div_of_nonneg_right
      (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ 1 := s.avg_le _ _ h

def penalty (c : Endgame.Condition) (b : List Bool) (p q : ℕ) : ℝ :=
  p * (((c.inserted.countP fun i => b.getD i false : ℕ) : ℝ) - c.inserted.length) +
    q * (((c.group.countP fun i => b.getD i false : ℕ) : ℝ) - c.minimum)

theorem penalty_nonneg {b : List Bool} {c : Endgame.Condition} (h : Endgame.Holds b c)
    (p q : ℕ) : 0 ≤ penalty c b p q :=
  have eq := List.countP_eq_length.mpr h.1
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr eq.ge)))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr h.2.2)))

structure Sheet where
  samples : Samples
  degree : ℕ
  spans : Domain
  blocks : List Block
  p : ℕ
  q : ℕ
  priceScale : ℕ
  terms : ℕ → Term
  constant : ℝ
  residual : ℕ → ℝ

def Sheet.moment (s : Sheet) (Y : Config) (i : ℕ) :=
  s.samples.avg fun k => (s.terms i).eval (Y ∘ s.samples.order k)

def Sheet.budget (s : Sheet) (Y : Config) :=
  s.samples.avg fun k =>
    let Z := Y ∘ s.samples.order k
    totalPrice s.spans s.degree Z - charge s.blocks Z

structure Valid (r : Receipt) (s : Sheet) : Prop where
  constant : (r.center : ℝ) ≤ scale * s.constant
  residual : Rounds s.residual 1 r.parts

structure Model (c : Endgame.Condition) (b : List Bool) (r : Receipt)
    (s : Sheet) (Y : Config) : Prop where
  domains : ∀ k, Covered s.spans (Y ∘ s.samples.order k)
  axes : ∀ i k, (s.terms i).event (Y ∘ s.samples.order k) →
    ∀ a ∈ (s.terms i).axes, a.Fits (Y ∘ s.samples.order k)
  localizers : ∀ k, ∀ B ∈ s.blocks, 0 ≤ B.weight (Y ∘ s.samples.order k)
  expansion : s.budget Y - penalty c b s.p s.q / 2^s.priceScale =
    s.constant + dot s.residual (s.moment Y) 1 r.parts

theorem comparison {c : Endgame.Condition} {b : List Bool} {r : Receipt}
    {s : Sheet} {Y : Config} (ok : r.accept = true)
    (hs : Valid r s) (ha : admissible Y) (he : Endgame.Holds b c)
    (h : Model c b r s Y) : 185.28753615 < energy Y :=
  have bounded : ∀ i, |s.moment Y i| ≤ 1 :=
    fun i => s.samples.avg_abs _ fun k => (s.terms i).bound _ (h.axes i k)
  have cost : s.budget Y ≤ energy Y :=
    s.samples.avg_le _ _ fun k =>
      have e : congruent (Y ∘ s.samples.order k) Y :=
        ⟨LinearIsometryEquiv.refl ℝ V, s.samples.order k, fun _ => rfl⟩
      have hu := admissible_congruent e ha
      have hm := price_lower hu (h.domains k) s.degree
      (sub_le_self _ (charge_nonneg _ hu (h.localizers k))).trans
        (hm.trans_eq (energy_congruent e))
  have hr := Receipt.floor ok hs.constant hs.residual bounded
  (hr.trans_eq h.expansion.symm).trans_le
    ((sub_le_self _ (div_nonneg (penalty_nonneg he s.p s.q) (by positivity))).trans cost)

end T22.Moment
