import T22.PriceModelDomain

/-! Late mesh and orbit prices reuse the full-angle localizers of the
last nine rows. For the reference graph the earlier edge classes are
kept as contacts, including after every averaging permutation. -/
noncomputable section
namespace T22.Price.Wide
open Finset Census Moment.Marked Rank.Labels
open scoped RealInnerProductSpace

def empty : Protect := fun _ _ => false
def previous (k : Fin 4) : Protect := fun i j => decide (Stages.orbit i j < k)

def Stable (q : ℕ) (a : Protect) (σ : Equiv.Perm Vertex) :=
  Iso q q σ ∧ ∀ i j, a i j = true → a (σ i) (σ j) = true

structure Plan (q : ℕ) (a : Protect) where
  samples : Moment.Samples
  stable : ∀ k, Stable q a (samples.order k)
  bits : ℕ
  degree : ℕ
  t : Moment.Marked.Table q

variable {Y : Config} {q w : ℕ} {a : Protect} {σ : Equiv.Perm Vertex}
  {k : Fin 4} {r : Sums.Budget} {active : Config → Prop}

def Plan.sheet (p : Plan q a) (w : ℕ) : Moment.Sheet where
  samples := p.samples
  degree := p.degree
  spans := Moment.Interval.span w
  blocks := p.t.blocks.map (Moment.Marked.Factor.block p.bits w)
  p := 0
  q := 0
  priceScale := 0
  terms i := (p.t.terms i).term w
  constant := p.t.constant
  residual := p.t.residual

def Identity (r : Sums.Budget) (w : ℕ) (p : Plan q a) (Y : Config) :=
  (p.sheet w).budget Y = p.t.constant +
    ∑ i ∈ range r.n, p.t.residual (i+1) * (p.sheet w).moment Y (i+1)

def Comparison (r : Sums.Budget) (q w : ℕ) (a : Protect) (active : Config → Prop) :=
  ∃ p : Plan q a, Sums.Fits r (p.sheet w) ∧
    ∀ Y, Context Y q → active Y → Identity r w p Y

theorem ordinary : Fixed q empty Y := fun _ _ _ e => Bool.false_ne_true e |>.elim

theorem prior (e : Stages.First k Y) : Fixed refCode (previous k) Y :=
  fun i j h ht => le_of_not_gt fun t =>
    e.2 _ (of_decide_eq_true ht) ⟨i,j,h,t,rfl⟩

theorem shift (d : Fixed q a Y) (e : Stable q a σ) : Fixed q a (Y ∘ σ) :=
  fun i j h ht => d _ _ ((e.1 i j).symm.trans h) (e.2 i j ht)

theorem setup (p : Plan q a) (h : Context Y q) (d : Fixed q a Y)
    (v : guard q w a = true) (k : Fin p.samples.n) :
    Setup (Y ∘ p.samples.order k) q w :=
  have hc := h.relabel (p.stable k).1
  ⟨hc,domain hc.s hc.c (shift d (p.stable k)) v⟩

theorem solved (hp : Supports) (h : Comparison r q w a active)
    (f : ∀ Y, active Y → Fixed q a Y) (v : guard q w a = true) :
    Sums.Checked r q active :=
  let ⟨p,hm,hi⟩ := h
  ⟨_,hm,fun Y s c g n hY =>
    have hc : Context Y q := ⟨s,c,g,n⟩
    have ht := setup p hc (f Y hY) v
    ⟨fun k => (ht k).domain,fun i _ k hk => (p.t.terms (i+1)).fits (ht k) hk,
      fun k _ hB =>
        let ⟨u,_,e⟩ := List.mem_map.mp hB
        e ▸ u.weight.nonneg (ht k) hp,
      hi Y hc hY⟩⟩

def Rows (xs : List (ℕ × ℕ)) :=
  ∀ i w, (i,w) ∈ xs → guard (Census.weak.row i) w empty = true

theorem both {xs ys : List (ℕ × ℕ)} (hx : Rows xs) (hy : Rows ys) : Rows (xs ++ ys) :=
  fun i w h => (List.mem_append.mp h).elim (hx i w) (hy i w)

theorem verified {xs : List (ℕ × ℕ)}
    (h : xs.all (fun e => guard (Census.weak.row e.1) e.2 empty) = true) : Rows xs :=
  fun i w hmem => List.all_eq_true.mp h (i,w) hmem

end T22.Price.Wide
