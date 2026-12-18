import T22.PriceChartReuse

/-! A price section depends on its opposite label and its two
endpoints. The weak and strong versions use the same twelve-column
array. A change of ordering merely permutes the three arrays. -/
noncomputable section
namespace T22.Price.Chart.Batch.Reuse
open CAP Rank.Labels Strong
open Tri (Weight Vec)
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

structure Checked (d : Detail) (q : ℕ) (i j k : Vertex) : Prop where
  full : Tile.check false (Fast.weight d i j k false) = true
  a : eligible q j k true → Tile.check true (Fast.weight d i j k true) = true
  b : eligible q i k true → Tile.check true (Fast.weight d j i k true) = true
  c : eligible q i j true → Tile.check true (Fast.weight d k i j true) = true

theorem test_eq (w : Bool) (g : Weight) :
    test w g (Rapid.scalarN g.a) (Rapid.scalarN g.b) (Rapid.scalarN g.c) = Tile.check w g :=
  by
    have force {α : Type} (x : ℕ) (f : ℕ → α) : frcN x f = f x := rfl
    simp only [test,board,line,Tile.check,Tile.tally,Tile.prices,force]

theorem paid (w : Bool) (g : Weight) (a b c : Vec)
    (ha : g.a = a) (hb : g.b = b) (hc : g.c = c)
    (h : test w g (Rapid.scalarN a) (Rapid.scalarN b) (Rapid.scalarN c) = true) :
    Tile.check w g = true :=
  by subst a; subst b; subst c; exact (test_eq w g).symm.trans h

variable {q : ℕ} {d : Detail} {i j k : Vertex}

theorem checked (hq : q < 2^234) (lt : i < j) (gt : j < k)
    (e : faceOK q d i j k = true) : Checked d q i j k := by
  have force {α : Type} (x : ℕ) (f : ℕ → α) : frcN x f = f x := rfl
  have ik := lt.trans gt
  simp only [faceOK,force,Bool.and_eq_true,Bool.or_eq_true,Speed.degree_eq hq,Nat.beq_eq] at e
  let base := Fast.weight d i j k false
  have e₀ : test false base (Rapid.scalarN base.a) (Rapid.scalarN base.b)
      (Rapid.scalarN base.c) = true := e.1.1.1
  refine ⟨(test_eq _ _).symm.trans e₀,?_,?_,?_⟩
  · intro h
    have hh := e.1.1.2.resolve_left (fun z => z.elim (h rfl).1 (h rfl).2)
    refine paid true _ base.a base.b base.c ?_ ?_ ?_ hh <;>
      simp only [base,Fast.weight,Part.merge,Fast.part,lt,gt,ik.asymm,
        if_true,if_false,Fast.oriented,Part.reverse]
  · intro h
    have hh := e.1.2.resolve_left (fun z => z.elim (h rfl).1 (h rfl).2)
    refine paid true _ base.b base.a base.c ?_ ?_ ?_ hh <;>
      simp only [base,Fast.weight,Part.merge,Fast.part,lt,gt,ik,lt.asymm,gt.asymm,ik.asymm,
        if_true,if_false,Fast.oriented,Part.reverse]
  · intro h
    have hh := e.2.resolve_left (fun z => z.elim (h rfl).1 (h rfl).2)
    refine paid true _ base.c base.a base.b ?_ ?_ ?_ hh <;>
      simp only [base,Fast.weight,Part.merge,Fast.part,lt,gt,ik.asymm,
        if_true,if_false,Fast.oriented,Part.reverse]

end T22.Price.Chart.Batch.Reuse
