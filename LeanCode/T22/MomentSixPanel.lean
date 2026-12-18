import T22.MomentAdjust

/-! Each certificate consists of four ordered triangle contributions.
Both embeddings of the four points have to satisfy the domain tests. -/
noncomputable section
namespace T22.Moment.QuadCharge
open Labelled

abbrev Triple := Label × Label × Label
abbrev Ticket := Triple × ℕ

def readTicket (Y : Config) (t : Ticket) : ℝ :=
  val3 t.2 (coord Y t.1.1 t.1.2.1) (coord Y t.1.1 t.1.2.2) (coord Y t.1.2.1 t.1.2.2)

structure Frame where
  i : Label
  j : Label
  k : Label
  l : Label
  deriving DecidableEq, Inhabited

structure Terms where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Inhabited

structure Panel where
  first : Frame
  second : Frame
  terms : Terms
  deriving DecidableEq, Inhabited

def Frame.tickets (r : Frame) (w : Terms) : List Ticket :=
  [((r.i,r.j,r.k),w.a), ((r.i,r.j,r.l),w.b), ((r.i,r.k,r.l),w.c), ((r.j,r.k,r.l),w.d)]

def Panel.tickets (p : Panel) : List Ticket :=
  p.first.tickets p.terms ++ p.second.tickets p.terms

end T22.Moment.QuadCharge
