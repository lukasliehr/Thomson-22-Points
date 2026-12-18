import T22.PriceSettled
import T22.PriceIncome
import T22.BillSpeedSound

/-! Verification of one disjoint final-mask slab. The index in each
entry is the index in the full 98,282-row input, without renumbering. -/
noncomputable section
namespace T22.Price.Settled
open CAP CAP.Enum Census Replay Dispatch Chunk

def test (q : ℕ) (p : Payload) (w : ℕ) : Bool :=
  Nat.blt q (Nat.shiftLeft 1 234) && Speed.total p && Speed.stars q p w && Simple.allOK q p

theorem sound {g w : ℕ} {p : Payload} (h : test g p w = true) : ∃ v, Valid g v :=
  let ⟨k,e⟩ := Bool.and_eq_true_iff.mp h
  let ⟨d,s⟩ := Bool.and_eq_true_iff.mp k
  let ⟨b,tp⟩ := Bool.and_eq_true_iff.mp d
  have hg : g < 2^234 := (Nat.blt_eq.mp b).trans_eq (Nat.one_shiftLeft _)
  have a : Quick.allOK g p = true := (Simple.allOK_eq g p).symm.trans e
  have ht := Speed.total_ok tp
  ⟨record p,⟨Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _⟩,
    fun i j hij z hz =>
      have raw := ((Bool.or_eq_true _ _).mp (Rank.Labels.allPairs_sound a i j)).resolve_left
        (fun f => Bool.false_ne_true (((Bool.not_eq_true' _).mp f).symm.trans (Nat.blt_eq.mpr hij)))
      have hv := test_sound (Quick.pair_ok hg raw) z hz
      by simpa only [lane,get_eq] using hv,
    Speed.ok hg s,
    by simpa only [checkTotal,amount_eq,decide_eq_true_eq] using ht⟩

def each (e : Entry) := frcN (split.row e.1) fun g => test g e.2.2 e.2.1

def block (a b : ℕ) (xs : List Entry) :=
  Nat.beq (ids a xs) ((finalMask >>> a) &&& CAP.mask (b-a)) &&
    allList (fun e => Nat.ble a e.1 && each e) xs

theorem checked {a b : ℕ} {xs : List Entry} (h : block a b xs = true) : Window a b :=
  let ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
  fun i lo hi t =>
    have hit : (ids a xs).testBit (i-a) = true := by
      rw [Nat.beq_eq.mp h₀, Nat.testBit_and, Nat.testBit_shiftRight, mask_eq,
        Nat.testBit_two_pow_sub_one, Nat.add_sub_of_le lo, decide_eq_true (by omega : i-a < b-a)]
      exact Bool.and_eq_true_iff.mpr ⟨t,rfl⟩
    let ⟨x,hx,eq⟩ := Chunk.lookup a _ xs hit
    let ⟨he,hp⟩ := Bool.and_eq_true_iff.mp ((allList_iff _ _).mp h₁ x hx)
    have ne := Nat.ble_eq.mp he
    have same : x.1 = i := by omega
    have hpay : test (split.row x.1) x.2.2 x.2.1 = true :=
      by simpa only [each,T22.Packed.Fast.force] using hp
    (congrArg (fun y => ∃ v, Valid (split.row y) v) same).mp (sound hpay)

end T22.Price.Settled
