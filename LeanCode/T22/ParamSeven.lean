import T22.PriceChartStatus
import T22.ForceValDomains

/-! The pole is label zero. Labels 1 through 8 are its completed
neighbors. The geometric hypothesis uses the genuine labeled link,
including the status and the angle of every incident triangle. -/
noncomputable section
namespace T22.Seven
open Finset Strong Price.Chart
open Rank (Label)
open Rank.TripleSum (gram)

def spokes : Finset Label := univ.filter fun i => i ≠ 0 ∧ i.val ≤ 8
def links : Finset (Label × Label) :=
  univ.filter fun p => p.1 < p.2 ∧ p.1 ≠ 0 ∧ p.2.val ≤ 8

def u (Y : Config) (i : Label) := gram Y 0 i

def sector (x y z : ℝ) :=
  angle z x y - (if x < 0.475 then turn x y z / 4
    else if y < 0.475 then turn y x z / 4 else 0)

def Region (x y z : ℝ) : Prop :=
  if x < 0.475 then x ∈ box true false ∧ y ∈ box false true ∧ z ∈ box false true
  else if y < 0.475 then y ∈ box true false ∧ x ∈ box false true ∧ z ∈ box false true
  else if z < 0.475 then z ∈ box true false ∧ x ∈ box false true ∧ y ∈ box false true
  else z ∈ box false false ∧ x ∈ box false false ∧ y ∈ box false false

structure Mesh (Y : Config) where
  e : Label → Label → Bool
  inside (i : Label) : i ≠ 0 → i.val ≤ 8 → 0.334 ≤ u Y i
  outside (i : Label) : 8 < i.val → u Y i ≤ 0.475
  strong (i j : Label) : (i,j) ∈ links → e i j = true →
    Region (u Y i) (u Y j) (gram Y i j)
  other (i j : Label) : (i,j) ∈ links → e i j = false → gram Y i j ≤ 0.475
  incidence (f : Label → ℝ) : ∑ p ∈ links,
      (if e p.1 p.2 then 1 else 0 : ℝ) * (f p.1 + f p.2) =
    2 * ∑ i ∈ spokes, f i
  total : (∑ p ∈ links, if e p.1 p.2 then
    sector (u Y p.1) (u Y p.2) (gram Y p.1 p.2) else 0) ≤ 2 * Real.pi

end T22.Seven
