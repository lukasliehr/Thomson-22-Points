import T22.PriceFrame

/-! Price certificates for two-face comparisons. Each edge receives
two distinct opposite vertices, two coupling vectors, and a transfer
between its two incident faces. All entries use the original labels. -/
noncomputable section
namespace T22.Price.Chart
open Real Finset FaceDraw Rank.Labels Strong
open Rank (pairs charge Pairs Label)
open scoped RealInnerProductSpace Classical

structure Plan where
  sheet : Sheet
  α : Label → ℝ
  β : Pairs
  fst : Label → Label → Label
  snd : Label → Label → Label
  a : Label → Label → V
  b : Label → Label → V
  transfer : Label → Label → ℝ → Bool → ℝ

structure Correct (q : ℕ) (p : Plan) : Prop where
  points (i j : Label) : i < j → edge q i j = true →
    p.fst i j < p.snd i j ∧ face q i j (p.fst i j) = true ∧
    face q i j (p.snd i j) = true ∧ edge q (p.fst i j) (p.snd i j) = false
  nonneg (i j : Label) : 0 ≤ p.β i j

namespace Plan

def faceLink (p : Plan) (i j k : Label) (t u v : ℝ) :=
  if k = p.fst i j then ⟪p.a i j+p.b i j,shape t u v 1⟫
  else ⟪p.a i j-p.b i j,shape t u v (-1)⟫

def routed (p : Plan) (q : ℕ) (k l i j : Label) (t : ℝ) : ℝ :=
  if edge q i j = true ∧ p.fst i j = k ∧ p.snd i j = l
    then toll (p.a i j) (p.b i j) t else 0

def subsidy (p : Plan) (q : ℕ) (k l : Label) (t : ℝ) : ℝ :=
  pairs fun i j => p.routed q k l i j t

def gross (p : Plan) (q : ℕ) (Y : Config) (i j : Label) :=
  if edge q i j then toll (p.a i j) (p.b i j) ⟪Y (p.fst i j),Y (p.snd i j)⟫ else 0

def term (p : Plan) (q : ℕ) (Y : Config) (i j k : Label) :=
  if face q i j k then p.faceLink i j k ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ else 0

variable {q : ℕ} {Y : Config} {p : Plan} {i j : Label}

theorem link_le (s : Census.State Y q) (f : Fan Y q) (h : Correct q p) (e : i < j) :
    (∑ k, p.term q Y i j k) ≤ p.gross q Y i j :=
  if he : edge q i j = true then
    let a := p.fst i j
    let b := p.snd i j
    let ⟨ne,ha,hb,_⟩ := h.points i j e he
    have sub : ({a,b}:Finset Label) ⊆ univ.filter (fun k => face q i j k = true) :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,ha⟩) (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨mem_univ _,hb⟩))
    have eq := (eq_of_subset_of_card_le sub
      ((common_faces s.toValidCounts i j he).trans_le (by simp [a,b,ne.ne]))).symm
    have hu := s.minimal.1.2
    have est := coupling (hu i) (hu j) (hu a) (hu b)
      (Fan.clip s he) (f.opposite ha hb ne.ne) (p.a i j) (p.b i j)
    by
      simp only [term,gross,he,if_true]
      rw [← sum_filter,eq,sum_pair ne.ne]
      simpa only [a,b,faceLink,if_true,if_neg ne.ne.symm,body] using est
  else by simp [term,face,gross,he]


theorem exchange (f : Label → Label → Label → Label → ℝ) :
    pairs (fun i j => pairs (f i j)) =
      pairs (fun k l => pairs (fun i j => f i j k l)) :=
  have commute (s : Finset (Label × Label)) :
      (∑ e ∈ s, ∑ d ∈ s, f e.1 e.2 d.1 d.2) =
        ∑ d ∈ s, ∑ e ∈ s, f e.1 e.2 d.1 d.2 := sum_comm
  have reform (g : Pairs) :
      pairs g = ∑ e ∈ univ.filter (fun e : Label × Label => e.1 < e.2), g e.1 e.2 :=
    by rw [sum_filter,Fintype.sum_prod_type]; rfl
  by simp only [reform]; exact commute _

theorem forward (h : Correct q p) (Y : Config) (i j : Label) (e : i < j) :
    p.gross q Y i j =
      pairs (fun k l => if edge q k l then 0 else p.routed q k l i j ⟪Y k,Y l⟫) :=
  if he : edge q i j = true then
    let ⟨ne,_,_,hf⟩ := h.points i j e he
    have term (k l : Label) :
        (if k < l then (if edge q k l then 0 else p.routed q k l i j ⟪Y k,Y l⟫) else 0) =
        if k = p.fst i j then (if l = p.snd i j then p.gross q Y i j else 0) else 0 :=
      if hk : k = p.fst i j then
        if hl : l = p.snd i j then by simp [hk,hl,ne,hf,gross,routed,he]
        else by simp [routed,hl,Ne.symm hl,hk]
      else by simp [routed,hk,Ne.symm hk]
    by simp only [pairs,term,← ite_sum_zero]; simp
  else by simp [gross,he,pairs,routed]


def subsidyBill (p : Plan) (q : ℕ) (Y : Config) (k l : Label) :=
  if edge q k l then 0 else p.subsidy q k l ⟪Y k,Y l⟫

theorem coupling_total (s : Census.State Y q) (f : Fan Y q) (h : Correct q p) :
    pairs (fun i j => ∑ k, p.term q Y i j k) ≤ pairs (p.subsidyBill q Y) :=
  let F := fun i j k l => if edge q k l then 0 else p.routed q k l i j ⟪Y k,Y l⟫
  calc
    _ ≤ pairs (p.gross q Y) := Rank.pairs_mono fun _ _ => link_le s f h
    _ = pairs (fun i j => pairs (F i j)) := Rank.pairs_congr (forward h Y)
    _ = pairs (fun k l => pairs (fun i j => F i j k l)) := exchange F
    _ = _ := Rank.pairs_congr fun k l _ => by
      cases e : edge q k l <;> simp [F,subsidyBill,subsidy,e,pairs]

end Plan
end T22.Price.Chart
