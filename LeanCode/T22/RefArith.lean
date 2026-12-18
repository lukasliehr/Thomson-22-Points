/-! Integer summation of directed triple credits, pair losses and fixed costs.
A unit is 10⁻³⁰. Triple entries include a bias of 2^127. Adapted from
the 18-point ledger, with the four chord types checked separately. -/
namespace T22.Labelled
noncomputable section


structure Ledger where
  triples : List Nat
  losses : Nat
  roots : Nat
  traces : Nat

def slot (n i : Nat) : Nat := Nat.land (2^128-1) (Nat.shiftRight n (128*i))

def Ledger.net (t : Ledger) (i j k : Nat) : Nat :=
  slot (t.triples.getD i 0) (j * 22 + k)

def Ledger.loss (t : Ledger) (i j : Nat) : Nat := slot t.losses (i*22+j)

def sum22 (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k r => Nat.add r (f k)) 22

def Ledger.credit (t : Ledger) : Nat :=
  sum22 fun i => sum22 fun j => sum22 fun k =>
    if i != j && i != k && j != k then t.net i j k else 2^127

def Ledger.debit (t : Ledger) : Nat :=
  sum22 fun i => sum22 fun j => if i != j then t.loss i j else 0

def Ledger.fixed (t : Ledger) : Nat :=
  sum22 fun i => slot t.roots i + slot t.traces i

def Ledger.totalCheck (t : Ledger) (b : Nat) : Bool :=
  Nat.ble (22^3 * 2^127 + 3*t.debit + 6*t.fixed + 6*b*10^12) t.credit

end
end T22.Labelled
