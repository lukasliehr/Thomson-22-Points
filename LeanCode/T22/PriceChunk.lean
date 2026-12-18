import T22.PriceRun
import T22.RankNeeded

/-! Ordered coverage by a finite list of actual payloads. Empty ranges
need no special handling. The kernel compares the complete local bit mask. -/
noncomputable section
set_option Elab.async false
namespace T22.Price.Chunk
open CAP CAP.Enum Census Replay

abbrev Entry := ℕ × ℕ × Payload

def each (e : Entry) : Bool :=
  frcN (split.row e.1) fun g => Quick.all g e.2.2 e.2.1

def ids (start : ℕ) : List Entry → ℕ
  | [] => 0
  | x :: xs => (1 <<< (x.1-start)) ||| ids start xs

def requested (a b : ℕ) := (Dispatch.afterMask >>> a) &&& mask (b-a)

def Closed (a b : ℕ) := ∀ i, a ≤ i → i < b → Dispatch.neededAfter i = true →
    ∃ w, Valid (split.row i) w

def block (a b : ℕ) (xs : List Entry) :=
  Nat.beq (ids a xs) (requested a b) &&
    allList (fun e => Nat.ble a e.1 && each e) xs

theorem lookup (a k : ℕ) : ∀ xs : List Entry, (ids a xs).testBit k = true →
    ∃ x ∈ xs, x.1 - a = k
  | [], h => False.elim (by simp [ids] at h)
  | x::xs, h =>
    have e : x.1-a = k ∨ (ids a xs).testBit k = true :=
      by simpa only [ids,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
        decide_eq_true_eq] using h
    e.elim (fun eq => ⟨x,List.mem_cons_self,eq⟩)
      (fun r => let ⟨y,hy,hk⟩ := lookup a k xs r
                ⟨y,List.mem_cons_of_mem x hy,hk⟩)

theorem checked {a b : ℕ} {xs : List Entry} (h : block a b xs = true) : Closed a b :=
  let ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
  fun i lo hi t =>
    have hit : (ids a xs).testBit (i-a) = true := by
      rw [Nat.beq_eq.mp h₀, requested, Nat.testBit_and, Nat.testBit_shiftRight, mask_eq,
        Nat.testBit_two_pow_sub_one, Nat.add_sub_of_le lo, decide_eq_true (by omega : i-a < b-a)]
      exact Bool.and_eq_true_iff.mpr ⟨t,rfl⟩
    let ⟨x,hx,eq⟩ := lookup a _ xs hit
    let ⟨he,hp⟩ := Bool.and_eq_true_iff.mp ((allList_iff _ _).mp h₁ x hx)
    have ne := Nat.ble_eq.mp he
    have same : x.1 = i := by omega
    have hpay : Quick.all (split.row x.1) x.2.2 x.2.1 = true :=
      by simpa only [each,T22.Packed.Fast.force] using hp
    (congrArg (fun y => ∃ v, Valid (split.row y) v) same).mp (Quick.check hpay)

theorem join {i j k : ℕ} (a : Closed i j) (b : Closed j k) : Closed i k :=
  fun n lo hi h =>
    if m : n < j then a n lo m h else b n (le_of_not_gt m) hi h

end T22.Price.Chunk
