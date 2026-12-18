import T22.Nine
import T22.Stationary

/-! A28 and C18. The word is determined by the labelled configuration.
The closed upper endpoint in a numerical box is respected even though
equality belongs to the positive branch of the corresponding cut. -/
open scoped RealInnerProductSpace Classical
noncomputable section
namespace T22.Endgame

def product (Y : Config) (e : Edge) := ⟪Y e.1, Y e.2⟫

def marking (m : Mesh) (Y : Config) : List Bool :=
  m.edges.map (fun e => decide (product Y e < 0.475)) ++
  m.cuts.map (fun c => decide ((c.2 : ℝ) ≤ 1000 * product Y c.1))

theorem low_iff (Y : Config) (e : Edge) (c : ℕ) :
    decide ((c : ℝ) ≤ 1000 * product Y e) = true ↔ (c : ℝ) ≤ 1000 * product Y e :=
  decide_eq_true_iff

theorem high_of_clear {Y : Config} {e : Edge} {c : ℕ}
    (h : decide ((c : ℝ) ≤ 1000 * product Y e) = false) :
    1000 * product Y e ≤ c :=
  le_of_not_ge (of_decide_eq_false h)

def Mesh.adj (m : Mesh) (i j : Fin 22) :=
  (i,j) ∈ m.edges ∨ (j,i) ∈ m.edges

/-- The geometric hypotheses used for the last nine rows. -/
structure Realizes (m : Mesh) (Y : Config) : Prop where
  legal : Legal m (marking m Y)
  separated : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ < 0.795
  complete : ∀ i j, i ≠ j → 0.475 ≤ ⟪Y i,Y j⟫ → m.adj i j
  lower : ∀ e ∈ m.edges, 0.334978 ≤ product Y e
  height : ∀ i j k, m.adj i j → m.adj i k → m.adj j k →
    ∃ (v : V) (d : ℝ), ‖v‖ = 1 ∧ 0.817 < d ∧
      ⟪v,Y i⟫ = d ∧ ⟪v,Y j⟫ = d ∧ ⟪v,Y k⟫ = d ∧
      (product Y (i,j) < 0.475 →
        ∀ z, m.adj i z → m.adj j z → ⟪v,Y z⟫ ≤ d)

/-- C16 and C17 as explicit arithmetic claims. All conditions include
their prerequisites. Image tests are indexed separately. -/
def Comparisons : Prop :=
  ∀ (r : Row) (Y : Config), admissible Y → Stationary Y → Realizes r.mesh Y →
    ∀ c ∈ r.rules, Holds (marking r.mesh Y) c → 185.28753615 < energy Y

/-- Every legal marking satisfies one of the labelled numerical hypotheses. -/
theorem hits {r : Row} {Y : Config} (h : Realizes r.mesh Y) :
    ∃ c ∈ r.rules, Holds (marking r.mesh Y) c :=
  Classical.byContradiction fun hnone =>
    r.close _ h.legal fun c hc ht => hnone ⟨c,hc,ht⟩

theorem exclusion (hc : Comparisons) {r : Row} {Y : Config}
    (ha : admissible Y) (hs : Stationary Y) (h : Realizes r.mesh Y) :
    185.28753615 < energy Y :=
  let ⟨c,hm,ht⟩ := hits (r := r) h
  hc r Y ha hs h c hm ht

end T22.Endgame
