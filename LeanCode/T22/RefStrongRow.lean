import T22.RefStrongAxes

/-! 106-column packed vectors. Omit zero tails in the file, append the
bias at evaluation time, and verify both the reverse and the mass. -/
noncomputable section
namespace T22.Labelled.Seal
open CAP Finset

structure Raw where
  fw : ℤ
  rv : ℤ
  pad : ℕ
  mass : ℕ

def Raw.expand (r : Raw) : Fast.Row :=
  let b : ℕ := CAP.ones 112 106 * 2^47
  ⟨(r.fw + (b:ℤ)).toNat,(r.rv * 2^(112*r.pad) + (b:ℤ)).toNat,r.mass⟩

def Raw.empty : Raw := ⟨0,0,0,106*2^47⟩

def entry (r : Fast.Row) (j : ℕ) : ℤ := (CAP.slot 112 r.fw j : ℤ) - 2^47

def valid (r : Fast.Row) : Bool :=
  Nat.blt r.fw (2^(112*106)) && Nat.blt r.rv (2^(112*106)) &&
  Nat.beq r.mass (CAP.Wsos.dsum 112 (mask 112) 106 r.fw 0) &&
  CAP.Wsos.allN (fun a =>
    Nat.blt (CAP.slot 112 r.fw a) (2^48) &&
    Nat.beq (CAP.slot 112 r.rv (105-a)) (CAP.slot 112 r.fw a)) 106

theorem empty_valid : valid Raw.empty.expand = true := by decide +kernel

namespace Row
structure Facts (r : Fast.Row) : Prop where
  fw : r.fw < 2^(112*106)
  rv : r.rv < 2^(112*106)
  total : r.mass = ∑ a ∈ range 106, CAP.slot 112 r.fw a
  cells : ∀ a < 106, CAP.slot 112 r.fw a < 2^48
  reverse : ∀ a < 106, CAP.slot 112 r.rv (105-a) = CAP.slot 112 r.fw a

theorem facts {r : Fast.Row} (h : valid r = true) : Facts r :=
  let ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp h
  let ⟨h₀,hm⟩ := Bool.and_eq_true_iff.mp hh
  have hb := Bool.and_eq_true_iff.mp h₀
  have e := (CAP.Wsos.allN_iff _ _).mp ht
  ⟨Nat.blt_eq.mp hb.1, Nat.blt_eq.mp hb.2,
   by simpa only [CAP.Wsos.dsum_eq,zero_add] using Nat.eq_of_beq_eq_true hm,
   fun a ha => Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (e a ha)).1,
   fun a ha => Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (e a ha)).2⟩

theorem unsigned {r s : Fast.Row} (hr : Facts r) (hs : Facts s) :
    CAP.slot 112 (r.fw * s.rv) 105 =
      ∑ a ∈ range 106, CAP.slot 112 r.fw a * CAP.slot 112 s.fw a :=
  have h (i j : ℕ) (hi : i < 106) (hj : j < 106) :
      CAP.slot 112 r.fw i * CAP.slot 112 s.rv j < 2^96 :=
    have h₁ : CAP.slot 112 r.fw i < 2^48 := hr.cells i hi
    have h₂ : CAP.slot 112 s.rv j < 2^48 :=
      have hc := hs.reverse (105-j) (by omega)
      by rw [show 105-(105-j)=j by omega] at hc
         rw [hc]; exact hs.cells _ (by omega)
    (Nat.mul_lt_mul_of_lt_of_lt h₁ h₂).trans_eq (by norm_num)
  have he := CAP.slot_mul_packSum 112 106 (CAP.slot 112 r.fw) (CAP.slot 112 s.rv)
    (2^96) (by decide) (by decide) (by decide) h
  have e' : CAP.slot 112 (r.fw * s.rv) 105 =
      ∑ a ∈ range 106, CAP.slot 112 r.fw a * CAP.slot 112 s.rv (105-a) :=
    by simpa only [CAP.packSum_slot 112 106 _ hr.fw,CAP.packSum_slot 112 106 _ hs.rv] using! he
  e'.trans (sum_congr rfl fun a ha => congrArg (_ * ·) (hs.reverse a (mem_range.mp ha)))

theorem dot_correct {r s : Fast.Row} (hr : Facts r) (hs : Facts s) :
    Fast.dot r s = ∑ a ∈ range 106, entry r a * entry s a :=
  have h (a : ℕ) (_ha : a ∈ range 106) :
      (CAP.slot 112 r.fw a : ℤ) * CAP.slot 112 s.fw a + 2^94 -
        2^47 * ((CAP.slot 112 r.fw a : ℤ) + CAP.slot 112 s.fw a) =
          entry r a * entry s a :=
    by unfold entry; ring
  by simpa only [Fast.dot,unsigned hr hs,hr.total,hs.total,Nat.cast_sum,Nat.cast_mul,sum_sub_distrib,
       sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using!
       sum_congr (s₁ := range 106) rfl h

end Row

abbrev Store := List (List (List Raw))

def validStore (b : Store) : Bool := b.all fun c : List (List Raw) => c.all fun d : List Raw => d.all (fun v => valid v.expand)

def load (b : Store) (i : ℕ) : Fast.Row :=
  ((((b.getD (i/256) []).getD (i/16%16) []).getD (i%16) Raw.empty).expand)

theorem load_ok {b : Store} (h : validStore b = true) (i : ℕ) : Row.Facts (load b i) :=
  Row.facts <| Residual.every (fun v : Raw => valid v.expand) _ Raw.empty empty_valid
    (Residual.every (fun d : List Raw => d.all (fun v => valid v.expand)) _ [] rfl
      (Residual.every (fun c : List (List Raw) => c.all fun d : List Raw => d.all (fun v => valid v.expand)) b [] rfl h (i/256)) (i/16%16)) (i%16)

end T22.Labelled.Seal
