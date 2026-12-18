import T22.SplitStarTrail

/-! The ordinary cyclic check and the direct edge check can alternate
between parents. Both act on the same bank of original graph codes. -/
noncomputable section
namespace T22.Split.Stars
open Layers Drawing T22.Rank.Labels

def Branch (n q : ℕ) (children : Graph → Prop) : Prop :=
  PruneOpens n q children ∨ Stars.Covers n q children

inductive Plan : ℕ → Graph → Prop where
  | old {n q : ℕ} (p : PrunePlan n q) : Plan n q
  | go {n q : ℕ} (hn : n < 22) (children : Graph → Prop) (opened : Branch n q children)
      (next : ∀ t, children t → Layers.Budget (edge t) (n+1) → Plan (n+1) t) : Plan n q

def Visits (n : ℕ) (src : List Graph) :=
  ∀ g ∈ src, Layers.Budget (edge g) n → Plan n g

def Cases (a b : Flat) (n lo hi : ℕ) :=
  ∀ j, lo ≤ j → j < hi → Layers.Budget (edge (a.row j)) n →
    Branch n (a.row j) (fun g => g ∈ b.list)

variable {q n k lo mid hi : ℕ} {a b : Flat} {src : List Graph}

theorem Cases.rings (h : Orbits.Slice a b n lo hi) : Cases a b n lo hi :=
  fun j jl ju lim => .inl (h j jl ju lim)

theorem Cases.centers (h : Stars.Slice a b n lo hi) : Cases a b n lo hi :=
  fun j jl ju _ => .inr (h j jl ju)

theorem Cases.join (h : Cases a b n lo mid) (k : Cases a b n mid hi) : Cases a b n lo hi :=
  fun j jl ju => (lt_or_ge j mid).elim (h j jl) fun e => k j e ju

theorem Cases.next (h : Cases a b n 0 a.size) (hn : n < 22) (hs : Visits (n+1) b.list) :
    Visits n a.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ fun lim => Plan.go hn _ (h j (Nat.zero_le _) (List.mem_range.mp hj) lim) hs

theorem Visits.prior (h : Possible n src) : Visits n src :=
  fun g hg b => .old (h g hg b)

variable {G H : AdjTable} {u v x y : Vertex}

theorem Plan.advance (p : Plan n q) (hn : n < 22) (c : Contractible H u v x y)
    (best : Best H u v) (rule : Pivot (fours (merge H u v)) n H u v)
    (pair : Paired (merge H u v)) (size : (support (merge H u v)).card = n)
    (same : Same (edge q) (merge H u v)) (t : Trail (n+1) H) :
    ∃ g, Same (edge g) H ∧ Plan (n+1) g :=
  match p with
  | .old prior =>
    let ⟨g,e,h⟩ := prior.advance hn c best rule size same t.routed
    ⟨g,e,.old h⟩
  | .go _ children opened next =>
    have step : ∃ g, Same (edge g) H ∧ children g :=
      opened.elim (fun h => h.advance hn c best rule size same t.budget)
        (fun h => h.advance hn c best rule pair same t.budget)
    let ⟨g,e,hg⟩ := step
    ⟨g,e,next g hg (t.pull e)⟩

theorem follow (cover : PrefCovers k src) (closed : Visits k src)
    (bound : 6 ≤ k) (der : Trail n G) (lo : k ≤ n) (hi : n ≤ 22) :
    ∃ t, Same (edge t) G ∧ Plan n t :=
  have start {m : ℕ} {H : AdjTable} (e : k = m) (p : Trail m H) :
      ∃ t, Same (edge t) H ∧ Plan m t :=
    let ⟨t,ht,eq⟩ := cover _ (e.symm ▸ p.preferred)
    ⟨t,eq,e ▸ closed t ht (e.symm ▸ p.pull eq)⟩
  by
    induction der with
    | oct h cap => exact start (le_antisymm lo bound) (.oct h cap)
    | @contract n H u v a b c selected cap rule pair size prev ih =>
      exact if x : k ≤ n then
        let ⟨g,hg,checked⟩ := ih x (by omega)
        checked.advance hi c selected rule pair size hg (.contract c selected cap rule pair size prev)
      else start (by omega) (.contract c selected cap rule pair size prev)

theorem Plan.last {g : ℕ} (h : Plan 22 g) : Tail 8 22 g :=
  match h with
  | .old p => p.end_row
  | .go hn _ _ _ => False.elim ((lt_irrefl _) hn)

theorem from_visits (cover : PrefCovers k src) (lo : 6 ≤ k) (hi : k ≤ 22)
    (closed : Visits k src)
    (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (cap : ∀ i, T.degree i ≤ 8) (four : T.fours ≤ 4)
    (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  let ⟨_,e,h⟩ := follow cover closed lo (trail elig stack.linked cap four) hi le_rfl
  final_iso elig cap bound e h.last

end T22.Split.Stars
#print axioms T22.Split.Stars.from_visits
