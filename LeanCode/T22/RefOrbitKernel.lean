import T22.RefOrbitRun

noncomputable section
namespace T22.WeakOrbit
open Census Rank.Labels Labelled Labelled.Kronecker Entry Labelled.Seal

def permitted (k : Fin 4) (e : Edge) :=
  edge refCode e.1 e.2 && decide (k ≤ Price.Stages.orbit e.1 e.2)

namespace Local

def eligible (r : Local) (k : Fin 4) (i : Axis) :=
  face r.point && permitted k (side r.point i)

def clean (r : Local) :=
  face r.point ||
    ((r.base ++ r.part none).all (fun b => decide (b.1 < 7 ∨ b.1 = 8 ∨ b.1 = 9)) &&
      decide (∀ i, (r.bill i).cut = 0 ∧ r.coef i = 0))

def aligned (r : Local) (w : ℕ) :=
  decide (∀ i, (side r.point i).1 ≠ (side r.point i).2 ∧
    fits w (side r.point i) (r.bill i).key (r.bill i).g) &&
  r.routes.all (fun b => decide (b.correct w r.point))

def accept (r : Local) (g : Chart) (k : Fin 4) :=
  r.clean && r.aligned g.word && r.check g none &&
    decide (∀ i, r.eligible k i = true → r.check g (some i) = true)

end Local

def chargeList (l : List Local) := l.flatMap Local.charges

namespace Group

def fixed (r : Group) (g : Chart) (k : Fin 4) (bonus : ℤ) (l : List Bill) (cut : Bool) :=
  let coef := (r.base.getD 2 []).getD 0 0
  let term := r.amount g k bonus l cut
  if coef = 0 then price pairLayout 20 term r.due
  else price pairLayout 30 ((term.minus (Case.rounded coef)).plus (rat (Case.debit coef) (2^72))) r.due

def accept (r : Group) (g : Chart) (k : Fin 4) (bonus : ℤ) (l : List Bill) :=
  decide (r.key.1 ≠ r.key.2) &&
  r.inputs.all (fun a => decide (a.1.1 ≠ a.1.2 ∧ fits g.word a.1 r.key a.2)) &&
  r.fixed g k bonus l false &&
  (!r.weak k || r.fixed g k bonus l true)

end Group

def overhead (g : Chart) (rc zc : List ℕ) (i : L) :=
  price pairLayout 1 (g.mixed i i i (integer 1) (integer 1) (integer 1) (integer 0) (integer 0)).neg
    (-(rc.getD i.val 0 : ℕ) : ℤ) &&
  price pairLayout 1 (g.zonal i i (integer 1)).neg (-(zc.getD i.val 0 : ℕ) : ℤ)

end T22.WeakOrbit
