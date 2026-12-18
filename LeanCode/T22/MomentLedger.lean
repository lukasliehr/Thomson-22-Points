import T22.MomentPacked
import T22.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Section 7.1. Validate the lower constant and one absolute bound per
moment against a packed receipt. A zero coefficient can be discarded for
a null event or after a proved determinant elimination. -/
open Finset CAP
noncomputable section
namespace T22.Moment

def scale : ℝ := 2^60

theorem scale_pos : 0 < scale := pow_pos zero_lt_two _

def dot (coeff μ : ℕ → ℝ) (offset : ℕ) : List Packet → ℝ
  | [] => 0
  | a::as => (∑ i ∈ range a.n, coeff (offset + i) * μ (offset + i)) +
    dot coeff μ (offset + a.n) as

def Rounds (coeff : ℕ → ℝ) (offset : ℕ) : List Packet → Prop
  | [] => True
  | a::as => (∀ i < a.n, scale * |coeff (offset+i)| ≤ (slot 64 a.data i : ℝ)) ∧
    Rounds coeff (offset+a.n) as

theorem packet_bound {a : Packet} {coeff μ : ℕ → ℝ} {offset : ℕ}
    (ok : a.valid = true)
    (hc : ∀ i < a.n, scale * |coeff (offset+i)| ≤ (slot 64 a.data i : ℝ))
    (hm : ∀ i, |μ i| ≤ 1) :
    -(a.loss : ℝ) ≤ scale * ∑ i ∈ range a.n, coeff (offset+i) * μ (offset+i) :=
  have h (i : ℕ) (hi : i ∈ range a.n) :
      -(slot 64 a.data i : ℝ) ≤ scale * (coeff (offset+i) * μ (offset+i)) :=
    have hu : |scale * (coeff (offset+i) * μ (offset+i))| ≤ (slot 64 a.data i : ℝ) :=
      calc
        _ = scale * (|coeff (offset+i)| * |μ (offset+i)|) := by
          rw [abs_mul, abs_of_pos scale_pos, abs_mul]
        _ ≤ scale * |coeff (offset+i)| := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (abs_nonneg _) (hm _)) scale_pos.le
        _ ≤ _ := hc i (mem_range.mp hi)
    (abs_le.mp hu).1
  by simpa only [a.correct ok,Nat.cast_sum,sum_neg_distrib,mul_sum] using! sum_le_sum h

theorem residual_bound {coeff μ : ℕ → ℝ} (hm : ∀ i, |μ i| ≤ 1)
    (offset : ℕ) : ∀ parts : List Packet,
    parts.all Packet.valid = true → Rounds coeff offset parts →
    -(((parts.map Packet.loss).sum : ℕ) : ℝ) ≤ scale * dot coeff μ offset parts
  | [], _, _ => by simp [dot]
  | a::as, ok, hc =>
    let ⟨v,w⟩ := (Bool.and_eq_true (a.valid) (as.all Packet.valid)).mp ok
    let ⟨t,u⟩ := show (∀ i < a.n, scale * |coeff (offset+i)| ≤ (slot 64 a.data i : ℝ)) ∧
           Rounds coeff (offset+a.n) as from hc
    by simpa only [dot,List.map_cons,List.sum_cons,Nat.cast_add,neg_add,mul_add] using!
      add_le_add (packet_bound (offset := offset) (coeff := coeff) v t hm)
        (residual_bound hm (offset+a.n) as w u)

theorem Receipt.rounded {r : Receipt} (h : r.accept = true) :
    185.28753615 * scale + r.debit < (r.center : ℝ) :=
  have hi : 18528753615 * 2^60 + 100000000 * r.debit < 100000000 * r.center :=
    Nat.blt_eq.mp ((Bool.and_eq_true _ _).mp h).2
  have he : (18528753615:ℝ) * 2^60 + 100000000 * r.debit < 100000000 * r.center :=
    by exact_mod_cast hi
  by linarith only [he,show scale = (2:ℝ)^60 from rfl]

theorem Receipt.floor {r : Receipt} {c₀ : ℝ} {coeff μ : ℕ → ℝ} (h : r.accept = true)
    (hh : (r.center : ℝ) ≤ scale * c₀)
    (hc : Rounds coeff 1 r.parts) (hm : ∀ i, |μ i| ≤ 1) :
    185.28753615 < c₀ + dot coeff μ 1 r.parts :=
  have h0 := (Receipt.rounded h).trans_le hh
  have h1 : -(r.debit : ℝ) ≤ scale * dot coeff μ 1 r.parts :=
    residual_bound hm 1 r.parts ((Bool.and_eq_true _ _).mp h).1 hc
  lt_of_mul_lt_mul_left (a := scale) (by linarith only [h0,h1]) scale_pos.le

end T22.Moment
