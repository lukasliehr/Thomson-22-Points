import T22.SplitLate
import T22.SymSplitLookup

/-! Use the short packed permutation replay on both sides of a
terminal pool comparison. Empty references retain the original
scalar criterion. -/
noncomputable section
namespace T22.Split.LowRank.Term
open CAP CAP.Enum Layers Rank.Labels

def leaf (x p : ℕ) : Bool :=
  if Nat.beq p 0 then use (decorate x) Lanes.quick
  else
    match Census.pools[Terminal.poolRef p]? with
    | none => false
    | some b => frcN (Terminal.rowRef p) fun k =>
      Nat.blt k b.size &&
      frcN x fun u => frcN (Sym.unpack u) fun z =>
      frcN (b.row k) fun v => frcN (Sym.unpack v) fun y =>
      frcN (Terminal.relabel p) fun r => Sym.compareStar z y r

def test (a : Flat) : ℕ → ℕ → List Nat → Bool
  | k,h,[] => Nat.beq k h
  | k,h,p::l => leaf (a.key k) p && test a (Nat.succ k) h l

theorem leaf_eq (x p : ℕ) : leaf x p = Late.decideRow (decorate x) p := by
  unfold leaf Late.decideRow Late.agree
  split
  · exact use_eq _ _
  · cases Census.pools[Terminal.poolRef p]? with
    | none => rfl
    | some b => simp only [Sym.forced,Sym.compareStar_eq,Sym.matrix_eq]

theorem test_eq (a : Flat) (lo hi : ℕ) (xs : List ℕ) :
    test a lo hi xs = Late.test a lo hi xs := by
  induction xs generalizing lo with
  | nil => rfl
  | cons p xs ih =>
    rw [test,Late.test,leaf_eq,use_eq,ih]
    rfl

theorem checked {a : Flat} {lo hi : ℕ} {xs : List ℕ} (ok : test a lo hi xs = true) :
    Rejected a lo hi := Late.checked ((test_eq a lo hi xs).symm.trans ok)

end T22.Split.LowRank.Term
#print axioms T22.Split.LowRank.Term.checked
