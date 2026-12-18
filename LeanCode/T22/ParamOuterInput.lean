import T22.ParamOuterBound
import T22.PriceCalReplay

/-! Storage shared by the scalar and triangle chart replays. The address
of an ordered pair is 22*i+j, as in the original price payload. -/
noncomputable section
namespace T22.Price.Chart.Nonedge
open CAP Rank Rank.Labels Replay

abbrev Couplings := Fin 3 → ℕ
abbrev Transfer := Label → Label → ℝ → Bool → ℝ

structure Input where
  base : Payload
  fst : ℕ
  snd : ℕ
  a : Couplings
  b : Couplings
  A : ℕ
  B : ℕ
  na : ℕ
  nb : ℕ

namespace Input

def atFst (n : Input) (i j : Label) := vertex (slot 5 n.fst (ij i j))
def atSnd (n : Input) (i j : Label) := vertex (slot 5 n.snd (ij i j))

def coord (f : Couplings) (i j : Label) (k : Fin 3) : ℤ :=
  (slot 34 (f k) (ij i j):ℤ) - 2^33

def vec (f : Couplings) (i j : Label) : V :=
  WithLp.toLp 2 (fun k => 2*(coord f i j k:ℝ)/2^30)

def plan (n : Input) (α : Label → ℝ) (β : Pairs) (transfer : Transfer) : Plan :=
  ⟨(record n.base).sheet,α,β,n.atFst,n.atSnd,vec n.a,vec n.b,transfer⟩

def normAt (w : ℕ) (i j : Label) := slot 33 w (ij i j)
def totalAt (w : ℕ) (i j : Label) := slot 48 w (ij i j)

def table (n : Input) : Table :=
  ⟨totalAt n.A,totalAt n.B,(record n.base).cost⟩

end Input
end T22.Price.Chart.Nonedge
