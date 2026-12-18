import T22.SplitSkip

/-! Choice of a validated upper valence at the final layer.
The valence bound and the scalar test are pulled back to the same
representative and then the original solver's permutation is composed. -/
noncomputable section
open Finset T22.Rank.Labels
namespace T22.Split
open Drawing Layers
variable {D : ℕ}

def ExactEndpoint (D : ℕ) (g : Graph) := (∀ i, Rank.degree g i ≤ D) → Endpoints g

inductive Tail (D : ℕ) : ℕ → Graph → Prop where
  | endRow {g : Graph} (h : ExactEndpoint D g) : Tail D 22 g
  | grow {g n : ℕ} (hn : n < 22) (rs : List Ring)
      (order : allRings g n rs (fun _ _ => true) = true)
      (targets : Graph → Prop) (next : ∀ t, targets t → Tail D (n+1) t)
      (children : ∀ (i : Vertex) (R : Ring), i.val < n → rs[i.val]? = some R →
        ∀ s r, s+2 ≤ r → r < R.d → ¬ (s = 0 ∧ r+1 = R.d) →
          Best (newEdge g n i R s r) i (vertex n) → ∃ t, Same (newEdge g n i R s r) (edge t) ∧ targets t) : Tail D n g

variable {k n q g : ℕ} {H : AdjTable} {source : List Graph}

theorem Tail.advance (hc : Tail D n q) (hn : n < 22)
    (hs : Prefix n q → Selected q n H) :
    ∃ t, Same (edge t) H ∧ Tail D (n+1) t :=
  match hc with
  | .endRow _ => False.elim ((lt_irrefl _) hn)
  | .grow _ _ order _ next children =>
    let ⟨i,_,_,_,hi,cut,graphs⟩ := hs (active hn order)
    let ⟨R,hm,hr⟩ := next_member order i hi
    let ⟨s,r,a,b,c,same,best⟩ := pick_selected hn order hr cut graphs
    let ⟨t,eq,h⟩ := children i R hi hm s r a b c best
    ⟨t,transfer eq same,next t h⟩

theorem trace_tail {k n : ℕ} {source : List Graph} {H : AdjTable}
    (cover : PrefCovers k source) (closed : ∀ q ∈ source, Tail D k q)
    (bound : 6 ≤ k) (der : Preferred n H) (lo : k ≤ n) (hi : n ≤ 22) :
    ∃ t, Same (edge t) H ∧ Tail D n t :=
  have start {m : ℕ} {G : AdjTable} (e : k = m) (p : Preferred m G) :
      ∃ t, Same (edge t) G ∧ Tail D m t :=
    let ⟨t,ht,eq⟩ := cover _ (e.symm ▸ p)
    ⟨t,eq,e ▸ closed t ht⟩
  by
    induction der with
    | oct h => exact start (le_antisymm lo bound) (.oct h)
    | @contract n H u v a b c selected size prev ih =>
      exact if x : k ≤ n then
        let ⟨g,hg,checked⟩ := ih x (by omega)
        checked.advance hi (fun hp => c.selected selected hi size hg hp)
      else start (by omega) (.contract c selected size prev)


theorem endpoint {g : ℕ} (h : Tail D 22 g) : ExactEndpoint D g := by
  cases h with
  | endRow e => exact e
  | grow hn => omega

theorem final_iso {T : Atlas} {q g : ℕ} (elig : Eligible T q)
    (hdeg : ∀ i, T.degree i ≤ D)
    (bound : Rank.Scalar.net q ≤ 0) (same : Same (edge g) (relation T))
    (ok : Tail D 22 g) : Matches q :=
  let ⟨σ,p⟩ := same
  have h : Census.Iso q g σ :=
    fun i j => (p i j).trans (Bool.eq_iff_iff.mpr
      (relation_edge.trans (elig.encode (σ i) (σ j)).symm))
  have cap : ∀ i, Rank.degree g i ≤ D :=
    fun i => ((h.deg i).trans (elig.encode.degree _)).trans_le (hdeg _)
  let ⟨t,ht,τ,e⟩ := endpoint ok cap (survives elig bound h)
  ⟨t,ht,τ.trans σ,fun i j => (e i j).trans (h _ _)⟩

theorem finish {k : ℕ} {source : List Graph}
    (cover : PrefCovers k source) (lo : 6 ≤ k) (hk : k ≤ 22)
    (closed : ∀ q ∈ source, Tail D k q)
    (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (hdeg : ∀ i, T.degree i ≤ D)
    (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  let ⟨_,equiv,checked⟩ := trace_tail cover closed lo (prefer elig stack.linked) hk le_rfl
  final_iso elig hdeg bound equiv checked

end T22.Split

#print axioms T22.Split.finish
