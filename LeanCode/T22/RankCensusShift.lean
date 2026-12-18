import T22.RankCensusRing
import T22.SplitBoostPage

/-! A unified checked interval can include masked ring scans,
direct stars and the order-21 two-marker exclusion. -/
noncomputable section
namespace T22.Split.LowRank.Shift
open CAP CAP.Enum Rank.Labels Layers

def Range (a b : Flat) (n lo hi : ℕ) :=
  Strict.Visits (n+1) b.list → ∀ j, lo ≤ j → j < hi →
    Restrict.Bounds 3 0 n (edge (a.row j)) → JointLimit 3 n (edge (a.row j)) →
    Strict.Tree n (a.row j)

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List ℕ → Bool
  | lo,hi,[] => Nat.beq lo hi
  | lo,hi,z::xs =>
    (frcN (Nat.shiftRight z 2) fun u =>
       if Nat.beq (Nat.land z 3) 0 then track b n (a.row lo) u
       else frcN (a.row lo) fun q =>
         if Nat.beq (Nat.land z 3) 1 then Boost.inspect b n q u
         else Nat.beq n 21 && PairSkip.inspect q u) &&
      test a b n (Nat.succ lo) hi xs

variable {a b : Flat} {lo hi mid n : ℕ}

theorem Range.join (h : Range a b n lo mid) (k : Range a b n mid hi) : Range a b n lo hi :=
  fun next j jl ju => (lt_or_ge j mid).elim (h next j jl) fun e => k next j e ju

theorem check {xs : List ℕ} (hn : n < 22) (ok : test a b n lo hi xs = true) :
    Range a b n lo hi := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := Nat.beq_eq.mp ok
    exact fun _ _ _ _ => False.elim (by omega)
  | cons z l ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    rw [Sym.forced] at h
    refine Range.join ?_ (ih t)
    intro next j jl ju cap lim
    have e : j = lo := by omega
    subst j
    split at h
    · have opened := opens (decorated_layout (a.key lo)) hn h
      exact Strict.Tree.go hn _ (.inl opened)
        (fun q hq c m => next q (hq.resolve_right (fun bad => bad ⟨c,m⟩)) c m)
    · rw [Sym.forced] at h
      split at h
      · have opened := Boost.inspect_ok (decorated_layout (a.key lo)) hn h cap
        exact Strict.Tree.go hn _ (.inr opened)
          (fun q hq c m => next q ((hq.resolve_right (fun bad => bad m)).resolve_right
            (fun bad => bad c)) c m)
      · obtain ⟨same,proof⟩ := Bool.and_eq_true_iff.mp h
        have e := Nat.beq_eq.mp same
        subst n
        have opened := PairSkip.sound (b:=b) (decorated_layout (a.key lo)) proof
        exact Strict.Tree.go hn _ (.inl opened)
          (fun q hq c m => next q (hq.resolve_right (fun bad => bad ⟨c,m⟩)) c m)

theorem Range.next (h : Range a b n 0 a.size) (closed : Strict.Visits (n+1) b.list) :
    Strict.Visits n a.list :=
  fun _ hm =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hm
    e ▸ h closed j (Nat.zero_le _) (List.mem_range.mp hj)

end T22.Split.LowRank.Shift
#print axioms T22.Split.LowRank.Shift.check
#print axioms T22.Split.LowRank.Shift.Range.next
