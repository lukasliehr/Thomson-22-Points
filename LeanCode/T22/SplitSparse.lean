import T22.SplitSparse0
import T22.SplitSparse1
import T22.SplitSparse2
import T22.SplitDepth24

/-! Additional closed order-18 rows off the initial interval.
The indices are packed in 15-bit fields. Each selected index is checked
against all prospective splits of precisely that row. -/
noncomputable section
namespace T22.Split
open Drawing Layers Rank.Labels

theorem closed_scattered : Advanceable 18 halt.list :=
  have e : Advanceable 19 early22.list :=
    fun _ hm => False.elim (by simp [Flat.list,early22] at hm)
  Quick.Slice.next (stopped0.join (stopped1.join stopped2)) (by decide) e

def Discharged (j : ℕ) : Prop := ∃ k < 1509, Layers.pick k = j

theorem discharged {j : ℕ} (h : Discharged j) :
    Layers.Budget (edge (flat18.row j)) 18 → PlanStep 18 (flat18.row j) :=
  let ⟨k,hk,eq⟩ := h
  have f : halt.row k = flat18.row j :=
    (show halt.row k = dense18.row (Layers.pick k) from rfl).trans
      (by rw [dense18_eq,eq])
  closed_scattered _ (f ▸ halt.contains (j:=k) hk)

structure Frontier (stop lim : ℕ) : Prop where
  input : Seg 17 flat17 stop flat17.size
  output : ∀ j, 1024 ≤ j → j < lim → ¬ Discharged j →
    Layers.Budget (edge (flat18.row j)) 18 → PlanStep 18 (flat18.row j)

theorem Frontier.extend {stop lim : ℕ} (w : Frontier stop lim) :
    Cursor 17 flat17 flat18 stop 1024 lim :=
  ⟨w.input,fun j jl ju => Classical.byCases (p:=Discharged j)
    (fun hj => discharged hj) (w.output j jl ju)⟩

def Frontier24 := Frontier 28556 26542

theorem sparse24 (hc : Frontier24) (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (cap : ∀ i, T.degree i ≤ 8) (four : T.fours ≤ 4)
    (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  deep24 (Frontier.extend hc) T q elig stack cap four bound

end T22.Split
#print axioms T22.Split.sparse24
#print axioms T22.Split.Layers.order_ok
