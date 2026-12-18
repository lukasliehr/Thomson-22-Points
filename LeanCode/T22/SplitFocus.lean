import T22.SplitChoice

/-! Bounded continuation stages with exact row identities. Costly
endpoint verdicts are needed only on transitions consistent with
both the preferred-edge rule and the inherited maximum degree. -/
noncomputable section
open T22.Drawing Finset T22.Rank.Labels
namespace T22.Split
open Layers

def Opens (n q : ℕ) (children : Graph → Prop) :=
  Prefix n q ∧ ∀ i : Vertex, i.val < n → ¬ Shortcut (edge q) i →
    ∃ R, cycles q n i R = true ∧
      ∀ s r, s+2 ≤ r → r < R.d → ¬ (s=0 ∧ r+1=R.d) →
        Best (newEdge q n i R s r) i (vertex n) → Limited (newEdge q n i R s r) →
          ∃ t, Same (newEdge q n i R s r) (edge t) ∧ children t

inductive Focus : ℕ → Graph → Prop where
  | stop {n q : ℕ} (h : Tail 8 n q) : Focus n q
  | descend {n q : ℕ} (hn : n < 22) (children : Graph → Prop)
      (openAll : Opens n q children)
      (next : ∀ t, children t → Limited (edge t) → Focus (n+1) t) : Focus n q

variable {n q : ℕ} {H : AdjTable} {u v a b : Vertex}

theorem Opens.advance {children : Graph → Prop} (w : Opens n q children)
    (hn : n < 22) (c : Contractible H u v a b) (best : Best H u v)
    (size : (support (merge H u v)).card = n)
    (same : Same (edge q) (merge H u v)) (cap : Limited H) :
    ∃ g, Same (edge g) H ∧ children g :=
  let ⟨i,_,_,_,hi,live,cut,graphs⟩ := c.selected_live best hn size same w.1
  let ⟨_,hc,check⟩ := w.2 i hi live
  let ⟨s,r,a,d,k,same,best⟩ := selected_choice hn cut graphs hc
  let ⟨p,e⟩ := same
  let ⟨t,hs,ht⟩ := check s r a d k best (fun u => (degree_rename (p:=p) e u).trans_le (cap _))
  ⟨t,transfer hs same,ht⟩

theorem Focus.advance (f : Focus n q)
    (hn : n < 22) (c : Contractible H u v a b) (best : Best H u v)
    (size : (support (merge H u v)).card = n)
    (same : Same (edge q) (merge H u v)) (pr : Pruned (n+1) H) :
    ∃ g, Same (edge g) H ∧ Focus (n+1) g :=
  match f with
  | .stop t =>
    let ⟨g,e,hg⟩ := t.advance hn (fun hp => c.selected best hn size same hp)
    ⟨g,e,.stop hg⟩
  | .descend _ _ w next =>
    let ⟨g,e,hg⟩ := w.advance hn c best size same pr.limited
    ⟨g,e,next g hg (pr.pull e)⟩

def Sufficient (n : ℕ) (src : List Graph) : Prop :=
  ∀ q ∈ src, Limited (edge q) → Focus n q

theorem travel {k : ℕ} {source : List Graph}
    (cover : PrefCovers k source) (closed : Sufficient k source)
    (bound : 6 ≤ k) (der : Pruned n H) (lo : k ≤ n) (hi : n ≤ 22) :
    ∃ t, Same (edge t) H ∧ Focus n t :=
  have start {m : ℕ} {G : AdjTable} (e : k = m) (p : Pruned m G) :
      ∃ t, Same (edge t) G ∧ Focus m t :=
    let ⟨t,ht,eq⟩ := cover _ (e.symm ▸ p.preferred)
    ⟨t,eq,e ▸ closed t ht (p.pull eq)⟩
  by
    induction der with
    | oct h cap => exact start (le_antisymm lo bound) (.oct h cap)
    | @contract n H u v a b c selected cap size prev ih =>
      exact if x : k ≤ n then
        let ⟨g,hg,checked⟩ := ih x (by omega)
        checked.advance hi c selected size hg (.contract c selected cap size prev)
      else start (by omega) (.contract c selected cap size prev)

theorem Focus.end_row {g : ℕ} (h : Focus 22 g) : Tail 8 22 g :=
  match h with
  | .stop t => t
  | .descend hn _ _ _ => False.elim ((lt_irrefl _) hn)

theorem focused {k : ℕ} {src : List Graph}
    (cover : PrefCovers k src) (lo : 6 ≤ k) (hk : k ≤ 22)
    (closed : Sufficient k src)
    (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (cap : ∀ i, T.degree i ≤ 8)
    (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  let ⟨_,equiv,checked⟩ := travel cover closed lo (select_mesh elig stack.linked cap) hk le_rfl
  final_iso elig cap bound equiv checked.end_row

end T22.Split

#print axioms T22.Split.focused
