import T22.SplitThreeMarks

/-! The ordinary cyclic check and the direct edge check can alternate
between parents. Both act on the same bank of original graph codes. -/
noncomputable section
namespace T22.Split.Three
open Layers Drawing T22.Rank.Labels

def Branch (n q : ℕ) (children : Graph → Prop) : Prop :=
  PruneOpens n q children ∨ Three.Covers n q children

inductive Plan : ℕ → Graph → Prop where
  | old {n q : ℕ} (p : Stars.Plan n q) : Plan n q
  | go {n q : ℕ} (hn : n < 22) (children : Graph → Prop) (opened : Branch n q children)
      (next : ∀ t, children t → Layers.Budget (edge t) (n+1+1) → Plan (n+1) t) : Plan n q

def Visits (n : ℕ) (src : List Graph) :=
  ∀ g ∈ src, Layers.Budget (edge g) (n+1) → Plan n g

def Cases (a b : Flat) (n lo hi : ℕ) :=
  ∀ j, lo ≤ j → j < hi → Layers.Budget (edge (a.row j)) (n+1) →
    Branch n (a.row j) (fun g => g ∈ b.list)

variable {q n k lo mid hi : ℕ} {a b : Flat} {src : List Graph}

theorem Cases.rings (h : Orbits.Slice a b n lo hi) : Cases a b n lo hi :=
  fun j jl ju lim => .inl (h j jl ju lim.forget_one)

def Slice (a b : Flat) (n lo hi : ℕ) :=
  ∀ j, lo ≤ j → j < hi → Three.Covers n (a.row j) (fun g => g ∈ b.list)

theorem Cases.centers (h : Slice a b n lo hi) : Cases a b n lo hi :=
  fun j jl ju _ => .inr (h j jl ju)

theorem Slice.join (h : Slice a b n lo mid) (k : Slice a b n mid hi) :
    Slice a b n lo hi :=
  fun j jl ju => (lt_or_ge j mid).elim (h j jl) fun e => k j e ju

theorem Cases.join (h : Cases a b n lo mid) (k : Cases a b n mid hi) : Cases a b n lo hi :=
  fun j jl ju => (lt_or_ge j mid).elim (h j jl) fun e => k j e ju

theorem Cases.next (h : Cases a b n 0 a.size) (hn : n < 22) (hs : Visits (n+1) b.list) :
    Visits n a.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ fun lim => Plan.go hn _ (h j (Nat.zero_le _) (List.mem_range.mp hj) lim) hs

theorem Visits.prior (h : Stars.Visits n src) : Visits n src :=
  fun g hg b => .old (h g hg b.forget_one)

variable {G H : AdjTable} {u v x y : Vertex}

theorem Plan.advance (p : Plan n q) (hn : n < 22) (c : Contractible H u v x y)
    (best : Best H u v) (rule : Pivot (fours (merge H u v)) (n+1) H u v)
    (pair : Paired (merge H u v)) (size : (support (merge H u v)).card = n)
    (same : Same (edge q) (merge H u v)) (t : Trace3 (n+1) H) :
    ∃ g, Same (edge g) H ∧ Plan (n+1) g :=
  match p with
  | .old prior =>
    let ⟨g,e,h⟩ := prior.advance hn c best rule.forget_one pair size same t.ordinary
    ⟨g,e,.old h⟩
  | .go _ children opened next =>
    have step : ∃ g, Same (edge g) H ∧ children g :=
      opened.elim (fun h => h.advance hn c best rule.forget_one size same t.budget.forget_one)
        (fun h => h.advance hn c best rule pair same t.budget.forget_one)
    let ⟨g,e,hg⟩ := step
    ⟨g,e,next g hg (t.pull e)⟩

theorem follow (cover : PrefCovers k src) (closed : Visits k src)
    (bound : 6 ≤ k) (der : Trace3 n G) (lo : k ≤ n) (hi : n ≤ 22) :
    ∃ t, Same (edge t) G ∧ Plan n t :=
  have start {m : ℕ} {H : AdjTable} (e : k = m) (p : Trace3 m H) :
      ∃ t, Same (edge t) H ∧ Plan m t :=
    let ⟨t,ht,eq⟩ := cover _ (e.symm ▸ p.ordinary.preferred)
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
  | .old p => p.last
  | .go hn _ _ _ => False.elim ((lt_irrefl _) hn)

theorem from_visits (cover : PrefCovers k src) (lo : 6 ≤ k) (hi : k ≤ 22)
    (closed : Visits k src)
    (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (cap : ∀ i, T.degree i ≤ 8) (four : T.fours ≤ 3)
    (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  let ⟨_,e,h⟩ := follow cover closed lo (trace3 elig stack.linked cap four) hi le_rfl
  final_iso elig cap bound e h.last

end T22.Split.Three
#print axioms T22.Split.Three.from_visits
