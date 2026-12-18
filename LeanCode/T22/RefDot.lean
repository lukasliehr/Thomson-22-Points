import T22.RefUnordered
import CAP.Core.PackedMul
import CAP.Wsos.BoundValue

/-! Signed 106-column contractions. Each vector is stored in the forward
and reverse orders. The digit of order 105 in their product is the scalar
product. A bias of 2^47 and the two row sums recover its signed value. -/
noncomputable section
namespace T22.Labelled.Fast
open CAP Finset Factory

def biased (w i : ℕ) : ℕ :=
  let a := CAP.slot 48 w i
  if Nat.blt a (2^47) then 2^47 + a else 2^48 - a

theorem biased_eq (w i : ℕ) : (biased w i : ℤ) = (2:ℤ)^47 + signed 48 w i :=
  have h := CAP.slot_lt 48 w i
  have e : Nat.land (2^47-1) (CAP.slot 48 w i) = CAP.slot 48 w i % 2^47 :=
    (Nat.and_comm _ _).trans (Nat.and_two_pow_sub_one_eq_mod _ _)
  by simp only [biased,signed,show 48-1=47 by rfl,e,Nat.blt_eq]
     split_ifs <;> omega

theorem biased_bound (w i : ℕ) : biased w i < 2^48 :=
  by simp only [biased,Nat.blt_eq]; split_ifs <;> omega

structure Row where
  fw : ℕ
  rv : ℕ
  mass : ℕ

def rowOK (w d : ℕ) (r : Row) : Bool :=
  Nat.blt r.fw (2^(112*106)) &&
  Nat.blt r.rv (2^(112*106)) &&
  Nat.beq r.mass (CAP.Wsos.dsum 112 (mask 112) 106 r.fw 0) &&
  CAP.Wsos.allN (fun a =>
    Nat.beq (CAP.slot 112 r.fw a) (biased w (6*a+d)) &&
    Nat.beq (CAP.slot 112 r.rv (105-a)) (CAP.slot 112 r.fw a)) 106

def dot (r s : Row) : ℤ :=
  (CAP.slot 112 (r.fw * s.rv) 105 : ℤ) + 106 * 2^94 - 2^47 * ((r.mass : ℤ)+s.mass)

structure Good (w d : ℕ) (r : Row) : Prop where
  fw : r.fw < 2^(112*106)
  rv : r.rv < 2^(112*106)
  total : r.mass = ∑ a ∈ range 106, CAP.slot 112 r.fw a
  cells : ∀ a < 106, CAP.slot 112 r.fw a = biased w (6*a+d)
  reverse : ∀ a < 106, CAP.slot 112 r.rv (105-a) = CAP.slot 112 r.fw a

theorem good {w d : ℕ} {r : Row} (h : rowOK w d r = true) : Good w d r :=
  let ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp h
  let ⟨h₀,hm⟩ := Bool.and_eq_true_iff.mp hh
  have hb := Bool.and_eq_true_iff.mp h₀
  have e := (CAP.Wsos.allN_iff _ _).mp ht
  ⟨Nat.blt_eq.mp hb.1, Nat.blt_eq.mp hb.2,
   by simpa only [CAP.Wsos.dsum_eq,zero_add] using Nat.eq_of_beq_eq_true hm,
   fun a ha => Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (e a ha)).1,
   fun a ha => Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (e a ha)).2⟩

theorem unsigned {w u d e : ℕ} {r s : Row} (hr : Good w d r) (hs : Good u e s) :
    CAP.slot 112 (r.fw * s.rv) 105 =
      ∑ a ∈ range 106, CAP.slot 112 r.fw a * CAP.slot 112 s.fw a :=
  have h (i j : ℕ) (hi : i < 106) (hj : j < 106) :
      CAP.slot 112 r.fw i * CAP.slot 112 s.rv j < 2^96 :=
    have h₁ : CAP.slot 112 r.fw i < 2^48 := by rw [hr.cells i hi]; exact biased_bound _ _
    have h₂ : CAP.slot 112 s.rv j < 2^48 :=
      have hc := hs.reverse (105-j) (by omega)
      by rw [show 105-(105-j)=j by omega] at hc
         rw [hc,hs.cells _ (by omega)]; exact biased_bound _ _
    (Nat.mul_lt_mul_of_lt_of_lt h₁ h₂).trans_eq (by norm_num)
  have he := CAP.slot_mul_packSum 112 106 (CAP.slot 112 r.fw) (CAP.slot 112 s.rv)
    (2^96) (by decide) (by decide) (by decide) h
  have e' : CAP.slot 112 (r.fw * s.rv) 105 =
      ∑ a ∈ range 106, CAP.slot 112 r.fw a * CAP.slot 112 s.rv (105-a) :=
    by simpa only [CAP.packSum_slot 112 106 _ hr.fw,CAP.packSum_slot 112 106 _ hs.rv] using! he
  e'.trans (sum_congr rfl fun a ha => congrArg (_ * ·) (hs.reverse a (mem_range.mp ha)))

theorem dot_correct {w u d e : ℕ} {r s : Row} (hr : Good w d r) (hs : Good u e s) :
    dot r s = ∑ a ∈ range 106, signed 48 w (6*a+d) * signed 48 u (6*a+e) :=
  have h (a : ℕ) (ha : a ∈ range 106) :
      (CAP.slot 112 r.fw a : ℤ) * CAP.slot 112 s.fw a + 2^94 -
        2^47 * ((CAP.slot 112 r.fw a : ℤ) + CAP.slot 112 s.fw a) =
          signed 48 w (6*a+d) * signed 48 u (6*a+e) :=
    by rw [hr.cells a (mem_range.mp ha),hs.cells a (mem_range.mp ha),biased_eq,biased_eq]; ring
  by simpa only [dot,unsigned hr hs,hr.total,hs.total,Nat.cast_sum,Nat.cast_mul,sum_sub_distrib,
       sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using!
       sum_congr (s₁ := range 106) rfl h

end T22.Labelled.Fast
