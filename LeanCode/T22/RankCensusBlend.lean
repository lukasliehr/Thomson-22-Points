import T22.SplitBlend

/-! The low-degree histories are interleaved at the final split.
A single bit chooses the charged-marker rectangle or the cyclic scan.
Membership and the source index stay unchanged in either branch. -/
noncomputable section
namespace T22.Split.LowRank.Blend
open CAP CAP.Enum Layers Rank.Labels

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List ℕ → Bool
  | lo,hi,[] => Nat.beq lo hi
  | lo,hi,z::xs =>
    (frcN (Nat.shiftRight z 1) fun u =>
       if Nat.beq (Nat.land z 1) 0 then Fast.track 3 b n (a.row lo) u
       else frcN (a.row lo) fun g => Boost.inspect b n g u) &&
      test a b n (Nat.succ lo) hi xs

variable {a b : Flat} {lo hi n : ℕ}

theorem check {xs : List ℕ} (hn : n < 22) (ok : test a b n lo hi xs = true) :
    Joint.Mixed a b n lo hi := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := Nat.beq_eq.mp ok
    exact fun _ _ _ _ => False.elim (by omega)
  | cons z l ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    rw [Sym.forced] at h
    intro next j jl ju
    by_cases e : j = lo
    · subst j
      intro cap limit
      split at h
      · have opened := Fast.opens (decorated_layout (a.key lo)) hn ⟨cap,limit⟩ h
        exact Joint.Tree.go hn _ (.inl opened)
          (fun q hq c m => next q (hq.resolve_right (fun bad => bad ⟨c,m⟩)) c m)
      · rw [Sym.forced] at h
        have opened := Boost.inspect_ok (decorated_layout (a.key lo)) hn h cap
        exact Joint.Tree.go hn _ (.inr opened)
          (fun q hq c m => next q ((hq.resolve_right (fun bad => bad m)).resolve_right
            (fun bad => bad c)) c m)
    · exact ih t next j (by omega) ju

end T22.Split.LowRank.Blend
#print axioms T22.Split.LowRank.Blend.check
