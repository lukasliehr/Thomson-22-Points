import T22.BillCalProof

noncomputable section
namespace T22.Price.Cal.Light
open CAP CAP.Enum Rank Rank.Labels Replay Finset
open Simple (width slot40 sevenForce)
open Speed (pair_value stars_value)
open Chunk (Entry)

theorem test_eq {q : ℕ} (hg : q < 2^234) (p : Payload) (i j : Label) (M : Batch.Weights) :
    test q p i j (slot40 (M 0) i j) (slot40 (M 1) i j) (slot40 (M 2) i j)
      (slot40 (M 3) i j) (slot40 (M 4) i j) (slot40 (M 5) i j) (slot40 (M 6) i j) =
      Batch.testPair q p M i j := by
  let z := fun a => slot40 (M a) i j
  have force {α : Type} (x : ℕ) (F : ℕ → α) : frcN x F = F x := rfl
  have hw : width (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) = Batch.size z :=
    Simple.width_eq z
  unfold test Batch.testPair
  rw [chord_eq hg,force,force,force,hw,compare_eq hg]
  exact congrArg (fun op => Batch.validKind (kind q i j) && Batch.core q i j op) (atKey_eq p i j M _)

theorem fix_eq {q : ℕ} (hg : q < 2^234) (p : Payload) (M : Batch.Weights) (i j : Label) :
    fix q p (M 0) (M 1) (M 2) (M 3) (M 4) (M 5) (M 6) i j =
    (!Nat.blt i.val j.val || Batch.testPair q p M i j) := by
  unfold fix
  apply congrArg (fun x => !Nat.blt i.val j.val || x)
  exact (sevenForce _ _ _ _ _ _ _ (test q p i j)).trans (test_eq hg p i j M)

theorem allOK_eq {q : ℕ} (hg : q < 2^234) (p : Payload) :
    allOK q p = allPairs (fun i j => !(Nat.blt i.val j.val) || Batch.testPair q p (matrix p) i j) :=
  let M := matrix p
  have h := sevenForce (M 0) (M 1) (M 2) (M 3) (M 4) (M 5) (M 6)
    (fun a b c d e f g => allPairs (fix q p a b c d e f g))
  h.trans (congrArg allPairs (funext fun i => funext fun j => fix_eq hg p M i j))

theorem total_ok {p : Payload} (h : total p = true) : Batch.amountOK p = true :=
  have e := (Int.ofNat_lt.mpr (Nat.blt_eq.mp h))
  by
    simp only [Nat.mul_eq,Nat.add_eq] at e
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pair_value,stars_value] at e
    have hd := diagonal_eq p
    simp only [diagonal] at hd
    simp only [Batch.amountOK,amount_eq,Record.total,Cal.constant,decide_eq_true_eq]
    simp only [Lanes.add_spec,Nat.cast_sum] at e hd
    rw [show (record p).A = (p.A:ℤ) from rfl,show (record p).B = (p.B:ℤ) from rfl,
      show (record p).C = (p.C:ℤ) from rfl]
    linarith only [e,hd]

theorem sound {q w : ℕ} {p : Payload} (h : all q p w = true) :
    Batch.all q p w = true :=
  let ⟨k,e⟩ := Bool.and_eq_true_iff.mp h
  let ⟨d,s⟩ := Bool.and_eq_true_iff.mp k
  let ⟨b,tp⟩ := Bool.and_eq_true_iff.mp d
  have hg : q < 2^234 := (Nat.blt_eq.mp b).trans_eq (Nat.one_shiftLeft _)
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨b,total_ok tp⟩,s⟩, (allOK_eq hg p).symm.trans e⟩

def block (a b : ℕ) (xs : List Entry) :=
  Nat.beq (Chunk.ids a xs) (Batch.requested a b) &&
    allList (fun e => Nat.ble a e.1 && each e) xs

theorem each_ok (e : Entry) (h : each e = true) : Batch.each e = true := by
  have force {α : Type} (x : ℕ) (F : ℕ → α) : frcN x F = F x := rfl
  rw [each,force] at h
  rw [Batch.each,force]
  exact sound h

theorem done_subset {a b : ℕ} {xs : List Entry} (h : block a b xs = true) :
    Batch.Window a b :=
  let ⟨ids,rows⟩ := Bool.and_eq_true_iff.mp h
  Batch.done_subset (xs := xs) (Bool.and_eq_true_iff.mpr ⟨ids,
    (allList_iff _ xs).mpr fun e he =>
      let ⟨hn,hv⟩ := Bool.and_eq_true_iff.mp ((allList_iff _ xs).mp rows e he)
      Bool.and_eq_true_iff.mpr ⟨hn,each_ok e hv⟩⟩)

#print axioms done_subset
end T22.Price.Cal.Light
