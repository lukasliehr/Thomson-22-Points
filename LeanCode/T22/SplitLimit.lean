import T22.SplitTrim
import T22.SplitGate

/-! Bounded continuation stages with exact row identities. Costly
endpoint verdicts are needed only on transitions consistent with
both the preferred-edge rule and the inherited maximum degree. -/
noncomputable section
open T22.Drawing Finset T22.Rank.Labels
namespace T22.Split
open Layers

def TightOpens (n q : ℕ) (children : Graph → Prop) :=
  Prefix n q ∧ ∀ i : Vertex, i.val < n → ¬ Shortcut (edge q) i →
    ∃ R, cycles q n i R = true ∧
      ∀ s r, s+2 ≤ r → r < R.d → ¬ (s=0 ∧ r+1=R.d) →
        Best (newEdge q n i R s r) i (vertex n) → Layers.Budget (newEdge q n i R s r) (n+1) →
          ∃ t, Same (newEdge q n i R s r) (edge t) ∧ children t

inductive Tight : ℕ → Graph → Prop where
  | stop {n q : ℕ} (h : Tail 8 n q) : Tight n q
  | descend {n q : ℕ} (hn : n < 22) (children : Graph → Prop)
      (openAll : TightOpens n q children)
      (next : ∀ t, children t → Layers.Budget (edge t) (n+1) → Tight (n+1) t) : Tight n q

variable {n q : ℕ} {H : AdjTable} {u v a b : Vertex}

theorem TightOpens.advance {children : Graph → Prop} (w : TightOpens n q children)
    (hn : n < 22) (c : Contractible H u v a b) (best : Best H u v)
    (size : (support (merge H u v)).card = n)
    (same : Same (edge q) (merge H u v)) (cap : Layers.Budget H (n+1)) :
    ∃ g, Same (edge g) H ∧ children g :=
  let ⟨i,_,_,_,hi,live,cut,graphs⟩ := c.selected_live best hn size same w.1
  let ⟨_,hc,check⟩ := w.2 i hi live
  let ⟨s,r,a,d,k,same,best⟩ := selected_choice hn cut graphs hc
  let ⟨p,e⟩ := same
  let ⟨t,hs,ht⟩ := check s r a d k best (cap.pull ⟨p,e⟩)
  ⟨t,transfer hs same,ht⟩

theorem Tight.advance (f : Tight n q)
    (hn : n < 22) (c : Contractible H u v a b) (best : Best H u v)
    (size : (support (merge H u v)).card = n)
    (same : Same (edge q) (merge H u v)) (pr : Trimmed (n+1) H) :
    ∃ g, Same (edge g) H ∧ Tight (n+1) g :=
  match f with
  | .stop t =>
    let ⟨g,e,hg⟩ := t.advance hn (fun hp => c.selected best hn size same hp)
    ⟨g,e,.stop hg⟩
  | .descend _ _ w next =>
    let ⟨g,e,hg⟩ := w.advance hn c best size same pr.budget
    ⟨g,e,next g hg (pr.pull e)⟩

def Suitable (n : ℕ) (src : List Graph) : Prop :=
  ∀ q ∈ src, Layers.Budget (edge q) n → Tight n q

theorem travel4 {k : ℕ} {source : List Graph}
    (cover : PrefCovers k source) (closed : Suitable k source)
    (bound : 6 ≤ k) (der : Trimmed n H) (lo : k ≤ n) (hi : n ≤ 22) :
    ∃ t, Same (edge t) H ∧ Tight n t :=
  have start {m : ℕ} {G : AdjTable} (e : k = m) (p : Trimmed m G) :
      ∃ t, Same (edge t) G ∧ Tight m t :=
    let ⟨t,ht,eq⟩ := cover _ (e.symm ▸ p.preferred)
    ⟨t,eq,e ▸ closed t ht (e.symm ▸ p.pull eq)⟩
  by
    induction der with
    | oct h cap => exact start (le_antisymm lo bound) (.oct h cap)
    | @contract n H u v a b c selected cap size prev ih =>
      exact if x : k ≤ n then
        let ⟨g,hg,checked⟩ := ih x (by omega)
        checked.advance hi c selected size hg (.contract c selected cap size prev)
      else start (by omega) (.contract c selected cap size prev)

theorem Tight.end_row {g : ℕ} (h : Tight 22 g) : Tail 8 22 g :=
  match h with
  | .stop t => t
  | .descend hn _ _ _ => False.elim ((lt_irrefl _) hn)

theorem tighter {k : ℕ} {src : List Graph}
    (cover : PrefCovers k src) (lo : 6 ≤ k) (hk : k ≤ 22)
    (closed : Suitable k src)
    (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (cap : ∀ i, T.degree i ≤ 8) (four : T.fours ≤ 4)
    (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  let ⟨_,equiv,checked⟩ := travel4 cover closed lo (trimmed elig stack.linked cap four) hk le_rfl
  final_iso elig cap bound equiv checked.end_row


theorem TightOpens.ofOpens {children : Graph → Prop} (h : Opens n q children) :
    TightOpens n q children :=
  ⟨h.1,fun i hi live =>
    let ⟨R,hc,step⟩ := h.2 i hi live
    ⟨R,hc,fun s r hs hr e best cap => step s r hs hr e best cap.1⟩⟩

theorem Gate.Slice.tight {a b : Flat} (h : Gate.Slice a b n 0 a.size)
    (hn : n < 22) (hs : Suitable (n+1) b.list) : Suitable n a.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ (fun lim => Tight.descend hn _
      (TightOpens.ofOpens (h j (Nat.zero_le _) (List.mem_range.mp hj) lim.1)) hs)

end T22.Split

#print axioms T22.Split.tighter
