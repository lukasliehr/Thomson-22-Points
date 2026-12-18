import T22.ParamTensorBits

/-! An axis is represented by the first address of one of its 36
six-point lines and its stride. Only those addresses need to be read. -/
noncomputable section
namespace T22.Price.Chart.Tri.Cut
open CAP
set_option maxRecDepth 22000
set_option maxHeartbeats 0

def pattern (s i : ℕ) (r : Input) : Prop :=
  slot 64 (stripe s 0) i = (if r=0 then mask 64 else 0) ∧
  slot 64 (stripe s 1) i = (if r=1 then mask 64 else 0) ∧
  slot 64 (stripe s 2) i = (if r=2 then mask 64 else 0) ∧
  slot 64 (stripe s 3) i = (if r=3 then mask 64 else 0) ∧
  slot 64 (stripe s 4) i = (if r=4 then mask 64 else 0) ∧
  slot 64 (stripe s 5) i = (if r=5 then mask 64 else 0)

def Track (s p : ℕ) : Prop :=
  ∀ r : Input, p+s*r.val < 216 ∧ pattern s (p+s*r.val) r

instance (s p : ℕ) : Decidable (Track s p) := by unfold Track pattern; infer_instance

theorem x_axis : ∀ b c : Input, Track 36 (6*b.val+c.val) := by decide +kernel
theorem y_axis : ∀ a c : Input, Track 6 (36*a.val+c.val) := by decide +kernel
theorem z_axis : ∀ a b : Input, Track 1 (36*a.val+6*b.val) := by decide +kernel

theorem whole_slot (x i : ℕ) : slot 64 x i &&& mask 64 = slot 64 x i := by
  simp only [slot,Nat.land_eq,Nat.and_assoc,Nat.and_self]

theorem gather_slot {s i : ℕ} {r : Input} (h : pattern s i r) (f : Input → ℕ) :
    slot 64 (gather s (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)) i = slot 64 (f r) i := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  simp only [gather,lor_slot,land_slot,h₀,h₁,h₂,h₃,h₄,h₅]
  fin_cases r <;> simp +decide [whole_slot]

theorem slide (x p j : ℕ) :
    slot 64 (x <<< (64*j)) (p + j) = slot 64 x p := by
  rw [add_comm p,← slot_div,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

def tier (s x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => step s (tier s x k)

def low (s x : ℕ) :=
  left s x (tier s x 1) (tier s x 2) (tier s x 3) (tier s x 4) (tier s x 5)
def up (s x : ℕ) :=
  gather s (tier s x 5) (tier s x 4) (tier s x 3) (tier s x 2) (tier s x 1) x

theorem up_slot {s p : ℕ} (h : Track s p) (x : ℕ) (r : Input) :
    slot 64 (up s x) (p+s*r.val) = slot 64 (tier s x (5-r.val)) (p+s*r.val) :=
  gather_slot (h r).2 (fun j => tier s x (5-j.val))

theorem low_slot {s p : ℕ} (h : Track s p) (x : ℕ) (r : Input) :
    slot 64 (low s x) (p+s*r.val) = slot 64 (tier s x r.val) p := by
  have ht := (gather_slot (h r).2 (fun j => tier s x j.val <<< (64*(s*j.val)))).trans
    (slide _ _ _)
  have ha : 64*(s*2) = 128*s := by ring
  have hb : 64*(s*3) = 192*s := by ring
  have hc : 64*(s*4) = 256*s := by ring
  have hd : 64*(s*5) = 320*s := by ring
  simpa only [low,left,Nat.shiftLeft_eq',Nat.mul_eq,Fin.val_zero,Fin.val_one,
    show (2:Input).val = 2 by rfl,show (3:Input).val = 3 by rfl,show (4:Input).val = 4 by rfl,
    show (5:Input).val = 5 by rfl,ha,hb,hc,hd,mul_one,mul_zero,Nat.shiftLeft_zero] using! ht

end T22.Price.Chart.Tri.Cut
