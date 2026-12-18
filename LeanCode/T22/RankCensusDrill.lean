import T22.RankCensusStrict
import T22.RankCensusBlend

/-! Link final-layer strict cases with standard charged and cyclic cases. -/
noncomputable section
namespace T22.Split.LowRank.Drill
open CAP CAP.Enum Rank.Labels Layers

def Range (a b : Flat) (lo hi : ℕ) :=
  Joint.Visits 3 22 b.list → ∀ j, lo ≤ j → j < hi →
    Restrict.Bounds 3 0 21 (edge (a.row j)) → JointLimit 3 21 (edge (a.row j)) →
    Strict.Tree 21 (a.row j)

def test (a b : Flat) : ℕ → ℕ → List ℕ → Bool
  | lo,hi,[] => Nat.beq lo hi
  | lo,hi,z::xs =>
    (frcN (Nat.shiftRight z 1) fun u =>
       if Nat.beq (Nat.land z 1) 0 then Blend.test a b 21 lo (Nat.succ lo) [u]
       else Sparse.test b (a.row lo) u) &&
      test a b (Nat.succ lo) hi xs

variable {a b : Flat} {lo hi mid : ℕ}

theorem prior (h : Joint.Mixed a b 21 lo hi) : Range a b lo hi :=
  fun next j jl ju cap lim => .old (h next j jl ju cap lim)

theorem join (h : Range a b lo mid) (k : Range a b mid hi) : Range a b lo hi :=
  fun next j jl ju => (lt_or_ge j mid).elim (h next j jl) fun e => k next j e ju

theorem check {xs : List ℕ} (ok : test a b lo hi xs = true) : Range a b lo hi := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := Nat.beq_eq.mp ok
    exact fun _ _ _ _ => False.elim (by omega)
  | cons z l ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    rw [Sym.forced] at h
    refine join ?_ (ih t)
    split at h
    · exact prior (Blend.check (by decide) h)
    · intro next j jl ju cap lim
      have e : j = lo := by omega
      subst j
      have opened := Sparse.test_ok (decorated_layout (a.key lo)) h
      exact Strict.Tree.go (by decide) _ (.inl opened)
        (fun q hq c m => .old (next q (hq.resolve_right (fun bad => bad ⟨c,m⟩)) c m))

theorem next (h : Range a b 0 a.size) (closed : Joint.Visits 3 22 b.list) : Strict.Visits 21 a.list :=
  fun _ hm =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hm
    e ▸ h closed j (Nat.zero_le _) (List.mem_range.mp hj)

theorem step {n : ℕ} (hn : n < 22) (h : Slice 3 a b n 0 a.size)
    (closed : Strict.Visits (n+1) b.list) : Strict.Visits n a.list :=
  fun _ hm =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hm
    e ▸ fun cap lim => Strict.Tree.go hn _
      (.inl (Strict.Opens.prior (h j (Nat.zero_le _) (List.mem_range.mp hj) ⟨cap,lim⟩)))
      (fun q hq c m => closed q (hq.resolve_right (fun bad => bad ⟨c,m⟩)) c m)

end T22.Split.LowRank.Drill
#print axioms T22.Split.LowRank.Drill.check
#print axioms T22.Split.LowRank.Drill.step
