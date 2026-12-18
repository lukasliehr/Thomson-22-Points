import T22.MomentGateCosts
import T22.RankKernel
import CAP.Wsos.Gram

/-! Five possible insertion flags control the charge at a nonedge.
A one-path record uses the same common neighbor twice. -/
noncomputable section
namespace T22.Labelled.Seal.Gates
open Rank.Labels Moment.Interval Price Finset
open scoped RealInnerProductSpace

abbrev Plan := List ℕ
def cell (p : Plan) (i j : Label) := CAP.slot 656 (p.getD i.val 0) j.val
def fst (r : ℕ) := vertex (CAP.slot 5 (r >>> 1) 0)
def snd (r : ℕ) := vertex (CAP.slot 5 (r >>> 1) 1)
def alpha (r n : ℕ) := Factory.signed 128 (r >>> 16) n

variable (g : Gates)

def can (i j : Label) : Prop :=
  Rank.Labels.edge g.q i j = true ∧
  ((read g.word i j).shape.band.n = 3 → (read g.word i j).shape.band.p < 475000)

instance (i j : Label) : Decidable (g.can i j) := by unfold can; infer_instance

def paths (i j u v : Label) : Prop :=
  edge g.q i j = false ∧ edge g.q u i = true ∧ edge g.q u j = true ∧
  edge g.q v i = true ∧ edge g.q v j = true ∧
  ∀ x, edge g.q x i = true → edge g.q x j = true → x = u ∨ x = v

instance (i j u v : Label) : Decidable (g.paths i j u v) := by unfold paths; infer_instance

def possible (i j u v : Label) (a b c d e : Bool) : Prop :=
  (a → g.can u i) ∧ (b → g.can u j) ∧ (c → g.can v i) ∧ (d → g.can v j) ∧
  (e → g.can u v) ∧ (a → b → 6 ≤ Rank.degree g.q u) ∧
  (c → d → 6 ≤ Rank.degree g.q v) ∧
  (e → a = false ∧ b = false ∧ c = false ∧ d = false) ∧
  (u = v → a = c ∧ b = d ∧ e = false)

instance (i j u v : Label) (a b c d e : Bool) : Decidable (g.possible i j u v a b c d e) :=
  by unfold possible; infer_instance

def mark (Y : Config) (i j : Label) := decide (j ∈ actual Y g.q i)

theorem isMark (Y : Config) (i j : Label) : g.mark Y i j = true ↔ j ∈ actual Y g.q i :=
  ⟨of_decide_eq_true,decide_eq_true⟩

variable {Y : Config} {i j u v : Label}

theorem weak (s : Moment.Marked.Setup Y g.q g.word) (e : g.mark Y i j = true) : g.can i j :=
  let ⟨he,hl⟩ := inserted.mp ((g.isMark Y i j).mp e)
  have low : (span g.word i j).lo ≤ ⟪Y i,Y j⟫ :=
    (lt_or_gt_of_ne (different he)).elim (fun h => (s.domain i j h).1)
      (fun h => by rw [span,read_rev,real_inner_comm]; exact (s.domain j i h).1)
  ⟨he,fun h =>
    have hv : ((read g.word i j).shape.band.p:ℝ)/1000000 ≤ ⟪Y i,Y j⟫ :=
      by simpa only [span,Entry.box,Band.lo,h,if_true] using low
    by exact_mod_cast (show ((read g.word i j).shape.band.p:ℝ)<475000 by linarith only [hv,hl])⟩

theorem two_marks (s : Moment.Marked.Setup Y g.q g.word) (h : i ≠ j)
    (e : g.mark Y u i = true) (f : g.mark Y u j = true) : 6 ≤ Rank.degree g.q u :=
  have h₁ := (g.isMark _ _ _).mp e
  have h₂ := (g.isMark _ _ _).mp f
  have sub : ({i,j} : Finset Label) ⊆ actual Y g.q u := insert_subset_iff.mpr ⟨h₁,singleton_subset_iff.mpr h₂⟩
  have hl : 2 ≤ (actual Y g.q u).card :=
    by simpa only [card_pair h] using card_le_card sub
  (Nat.add_le_add_right hl 4).trans (s.separate u)

theorem independent (s : Moment.Marked.Setup Y g.q g.word) (e : g.mark Y u v = true)
    (hi : edge g.q u i = true) (hj : edge g.q v i = true) : g.mark Y u i = false :=
  let ⟨f,w⟩ := inserted.mp ((g.isMark _ _ _).mp e)
  Bool.eq_false_iff.mpr fun h => (inserted.mp ((g.isMark _ _ _).mp h)).2.not_ge
    (s.s.independent u v i f hi hj w)

theorem feasible (s : Moment.Marked.Setup Y g.q g.word) (ne : i ≠ j)
    (hp : g.paths i j u v) :
    g.possible i j u v (g.mark Y u i) (g.mark Y u j) (g.mark Y v i) (g.mark Y v j) (g.mark Y u v) :=
  let ⟨_,ui,uj,vi,vj,_⟩ := hp
  ⟨g.weak s,g.weak s,g.weak s,g.weak s,g.weak s,g.two_marks s ne,g.two_marks s ne,
   fun e =>
    have f := (g.isMark _ _ _).mpr (reverse.mp ((g.isMark _ _ _).mp e))
    ⟨g.independent s e ui vi,g.independent s e uj vj,g.independent s f vi ui,g.independent s f vj uj⟩,
   fun h => ⟨h ▸ rfl,h ▸ rfl,Bool.eq_false_iff.mpr (fun e => different (g.weak s e).1 h)⟩⟩

end T22.Labelled.Seal.Gates
