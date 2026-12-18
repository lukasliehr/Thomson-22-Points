import T22.PriceCalFinish
import T22.PriceChunk

/-! A contiguous group of calibrated records. The checked mask uses
all the original row positions and is exact even if the last group is short. -/
noncomputable section
namespace T22.Price.Cal.Batch
open CAP CAP.Enum Census Replay Chunk

def each (e : Entry) : Bool :=
  frcN (weak.row e.1) fun g => all g e.2.2 e.2.1

def requested (a b : ℕ) :=
  (CAP.mask (b-a)) ^^^ ((Stages.after_global >>> a) &&& CAP.mask (b-a))

def Window (a b : ℕ) := ∀ i, a ≤ i → i < b → Stages.after_global.testBit i = false →
    ∃ w, Cal.Valid (weak.row i) w

def Until (k : ℕ) := Window 0 k

def block (a b : ℕ) (xs : List Entry) :=
  Nat.beq (ids a xs) (requested a b) &&
    allList (fun e => Nat.ble a e.1 && each e) xs

theorem bound {a b i : ℕ} (lo : a ≤ i) (hi : i < b) (e : Stages.after_global.testBit i = false) :
    (requested a b).testBit (i-a) = true := by
  rw [requested,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,mask_eq,
    Nat.testBit_two_pow_sub_one,Nat.add_sub_of_le lo,decide_eq_true (by omega : i-a < b-a),e]
  rfl

theorem done_subset {a b : ℕ} {xs : List Entry} (h : block a b xs = true) : Window a b :=
  let ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
  fun i lo hi t =>
    have hit : (ids a xs).testBit (i-a) = true := (Nat.beq_eq.mp h₀).symm ▸ bound lo hi t
    let ⟨x,hx,eq⟩ := Chunk.lookup a _ xs hit
    let ⟨he,hp⟩ := Bool.and_eq_true_iff.mp ((allList_iff _ _).mp h₁ x hx)
    have ne := Nat.ble_eq.mp he
    have same : x.1 = i := by omega
    have hpay : all (weak.row x.1) x.2.2 x.2.1 = true :=
      by simpa only [each,T22.Packed.Fast.force] using hp
    (congrArg (fun y => ∃ v, Cal.Valid (weak.row y) v) same).mp ⟨_,checked hpay⟩

theorem join {i j k : ℕ} (a : Window i j) (b : Window j k) : Window i k :=
  fun n lo hi h =>
    if m : n < j then a n lo m h else b n (le_of_not_gt m) hi h

theorem finish {k : ℕ} (c : Window k 16060) (h : Until k) : Checks :=
  fun i hi => join h c i (Nat.zero_le _) hi

end T22.Price.Cal.Batch
