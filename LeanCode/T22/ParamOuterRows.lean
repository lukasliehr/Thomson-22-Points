import T22.ParamOuterRun

/-! Reconcile the natural-number checker with signed integer prices
using the same Gram gather and pair offsets as the other price screens. -/
noncomputable section
namespace T22.Price.Chart.Nonedge.Input
open CAP CAP.Enum Rank Rank.Labels Replay
open Cal.Batch (Weights size mag column high signed size_eq mag_eq column_eq)
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem cost_eq (z : Weights) (b : Lanes.Box) (I : Info) (A B : ℕ) (x : ℤ) :
    cost z b I A B (offset (signed ∘ z) x A B).toNat =
      packedWord (signed ∘ z) x b I A B := by
  simp only [cost,packedWord,Function.comp_apply,mag_eq,column_eq]
  rfl

theorem accepts_ok {z : Weights} {d A B P N : ℕ} {x : ℤ}
    (he : (P:ℤ) - N = 2^63-x) (h : accepts z d A B P N = true) :
    check (signed ∘ z) x d A B = true :=
  let n := N + (size z * 268435456 + (A+B)*536870911)
  have e : offset (signed ∘ z) x A B = (P:ℤ) - n :=
    by simp only [n,offset,← he,size_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  have f {α : Type} (x : ℕ) (g : ℕ → α) : frcN x g = g x := rfl
  let ⟨hd,hg⟩ := Bool.and_eq_true_iff.mp h
  have hh : (Nat.ble n P && Nat.blt (Nat.add (Nat.add (Nat.sub P n) (Nat.mul (size z) 536870912))
      (Nat.mul (Nat.add A B) 536870912)) (Nat.shiftLeft 1 64) &&
      Nat.beq (Nat.land (cost z (Cal.basis d) (info d) A B (Nat.sub P n)) high) high) = true :=
    by simpa only [f,n,Nat.add_eq,Nat.mul_eq] using hg
  let ⟨pair',last⟩ := Bool.and_eq_true_iff.mp hh
  let ⟨valid',small⟩ := Bool.and_eq_true_iff.mp pair'
  have lo : 0 ≤ offset (signed ∘ z) x A B :=
    e.symm ▸ sub_nonneg.mpr (Nat.cast_le.mpr (Nat.ble_eq.mp valid'))
  have eq : Nat.sub P n = (offset (signed ∘ z) x A B).toNat := by rw [e,Nat.sub_eq]; omega
  have hi : 2^64-(2:ℕ)^63 = 9223372036854775808 := by decide +kernel
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd,decide_eq_true lo⟩,
      by rw [eq,size_eq] at small; exact small⟩,
      by rw [eq,cost_eq] at last; rw [hi]; exact last⟩

variable {q : ℕ} {n : Input} {i j : Label}

theorem stage_ok {M : Weights} {z : TypeKey} (h : stage n M i j z = true) :
    check (get M i j) ((record n.base).cost i j z) z.index (totalAt n.A i j) (totalAt n.B i j) = true :=
  have e := (Packed.Fast.force z.index (fun d =>
    accepts (fun t => slot 40 (M t) (i.val+23*j.val)) d (totalAt n.A i j) (totalAt n.B i j)
      (Quick.credit z) (Quick.debit n.base i j z))).symm.trans h
  accepts_ok (z := fun t => slot 40 (M t) (i.val+23*j.val)) (Quick.net_eq n.base i j z) e

theorem label_check (h : valid q n = true) (e : i < j) :
    pair q n (matrix n.base) i j = true :=
  ((Bool.or_eq_true _ _).mp (allPairs_sound (Bool.and_eq_true_iff.mp h).2 i j)).resolve_left
    (fun f => Bool.false_ne_true (((Bool.not_eq_true' _).mp f).symm.trans (Nat.blt_eq.mpr e)))

theorem rows (h : valid q n = true) (e : i < j) (he : edge q i j = false)
    (z : TypeKey) (hz : z.allowed q i j) :
    check (fun k => gram (record n.base).F k i j) ((record n.base).cost i j z) z.index
      (totalAt n.A i j) (totalAt n.B i j) = true := by
  have hg : q < 2^234 :=
    (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1).1).trans_eq (Nat.one_shiftLeft _)
  have hb := label_check h e
  have hc : Cal.Batch.core q i j (stage n (matrix n.base) i j) = true := by
    simp only [pair,Quick.neighbors,Direct.Wide.neigh_eq hg i,Direct.Wide.neigh_eq hg j,
      Direct.Fast.common_eq',he,Bool.false_eq_true,if_false] at hb
    rw [Cal.Batch.core,if_neg (Bool.eq_false_iff.mp he)]
    exact hb
  rw [← get_eq]
  exact stage_ok (Cal.Batch.core_sound hc z hz)

theorem edge_check (h : valid q n = true) (e : i < j) (he : edge q i j = true) :
    n.atFst i j < n.atSnd i j ∧ Strong.face q i j (n.atFst i j) = true ∧
      Strong.face q i j (n.atSnd i j) = true ∧ edge q (n.atFst i j) (n.atSnd i j) = false ∧
      normOK n.a n.na i j = true ∧ normOK n.b n.nb i j = true := by
  have hb := label_check h e
  simp only [pair,he,if_true,frame,Bool.and_eq_true,Bool.not_eq_true',Nat.blt_eq] at hb
  exact ⟨hb.1.1.1.1.1,hb.1.1.1.1.2,hb.1.1.1.2,hb.1.1.2,hb.1.2,hb.2⟩

theorem points (h : valid q n = true) (i j : Label) (e : i < j) (he : edge q i j = true) :
    n.atFst i j < n.atSnd i j ∧ Strong.face q i j (n.atFst i j) = true ∧
      Strong.face q i j (n.atSnd i j) = true ∧ edge q (n.atFst i j) (n.atSnd i j) = false :=
  let ⟨a,b,c,d,_⟩ := edge_check h e he
  ⟨a,b,c,d⟩

end T22.Price.Chart.Nonedge.Input
