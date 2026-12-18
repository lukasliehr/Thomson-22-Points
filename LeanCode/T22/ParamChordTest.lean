import T22.ParamChordData
import T22.PriceCalPacked

/-! The exact inequality for each entry is checked after multiplying
by the positive denominators of its square-root tangent. -/
noncomputable section
namespace T22.Price.Chart.Nonedge
open CAP Finset
open Cal (J Segment Row row basis fits)
open Cal.Core (den mon3 grid)
open Lanes (Box left right every)

def cubeR (a b : ℤ) (j : ℕ) : ℤ := 1024*grid^16*mon3 a b j
def length (w : ℕ) (j : Row) : ℤ := 2^29-1-(slot 64 w j : ℤ)
def center (w : ℕ) (s : Segment) : ℤ := slot 32 w s
def precision : ℤ := 1000000000

def line (c y d u : ℤ) : Bool :=
  decide (0 < c) &&
    decide (2^26*(c*c*d + precision*precision*y) ≤ u*(2*c*precision*d))

def entry (b : Box) (I : Info) (s : Segment) (j : J) : Bool :=
  let a := left b s
  let h := right b s
  let d := den a h j
  let y := cubeR a h j
  line (center I.centerP s) (4*d-y) d (length I.upper (row s j)) &&
    line (center I.centerM s) y d (length I.lower (row s j))

def accepted (d : ℕ) : Bool :=
  fits (info d).upper && fits (info d).lower &&
  every (fun s => every (entry (basis d) (info d) s))

def Certified (d : ℕ) : Prop := accepted d = true

end T22.Price.Chart.Nonedge
