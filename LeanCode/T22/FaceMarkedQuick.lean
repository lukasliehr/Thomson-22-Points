import T22.FaceMarkedFast

/-! Skip identically zero rows at the repeated labels. Reuse a
fixed-denominator sum for each nonzero share and the common minorant.
All operations still model the very same two-variable Gram terms. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

namespace Swift

open Piece
variable (g : Marked)

def X₀ := variableAt pairLayout 0

def direct (i j k : Label) :=
  let w := g.shareWord i j k
  if Nat.beq w 0 then integer 0
  else sum X₀ (signed 56 w) (2^42) (2*g.degree)

def split (i j : Label) :=
  sumF fun k : Label => if i ≠ k ∧ j ≠ k then direct g i j k else integer 0

theorem direct_eq {i j : Label} (h : i ≠ j) (k : Label) :
    Models pairLayout (direct g i j k) (plug (g.share i j k) ((segment g.word i j).affine 0)) := by
  unfold direct
  dsimp only
  split
  · rename_i empty
    exact Models.zero.congr (by simp [Marked.share,Nat.beq_eq.mp empty,signed_zero,plug])
  rw [eq _ _ (by decide : 0 < (2:ℕ)^42) (by decide : 0 < X₀.den)]
  exact g.sharesAt_eq k (g.at_axis _ h 0)

theorem split_eq {i j : Label} (h : i ≠ j) :
    Models pairLayout (split g i j)
      (∑ k, if i ≠ k ∧ j ≠ k then plug (g.share i j k) ((segment g.word i j).affine 0) else 0) :=
  Models.sumF fun k : Label =>
    if e : i ≠ k ∧ j ≠ k then by simpa only [if_pos e] using direct_eq g h k
    else by simpa only [if_neg e] using (Models.zero (P := pairLayout))

def left (i j : Label) (u : Entry) : Entry :=
  if g.nullIndex i j then integer 0
  else
    let o := integer 1
    let z := integer 0
    ((g.rooted i i j o u u z X₀).plus (g.rooted i j i u o u X₀ z)).plus
      (g.rooted i j j u u o X₀ X₀)

def line (i j : Label) (u : Poly) :=
  g.forms.rootPoly i i j 1 u u + g.forms.rootPoly i j i u 1 u + g.forms.rootPoly i j j u u 1

theorem left_eq (ok : validStore g.rows = true) (hb : g.empty = true)
    {i j : Label} {u : Entry} {U : Poly}
    (hu : Models pairLayout u U) (hx : g.Good pairLayout i j X₀ U) :
    Models pairLayout (left g i j u) (line g i j U) := by
  unfold left
  split
  · rename_i hv
    apply Models.zero.congr
    have hz {v w : Label} (e : v = j ∨ w = j) (a b c : Poly) :
        g.forms.rootPoly i v w a b c = 0 := by
      simp only [Data.rootPoly,forms,root]
      apply sum_eq_zero
      intro p _
      rcases e with rfl|rfl <;> simp [feat_zero hb hv p,plug]
    rw [line,hz (.inr rfl),hz (.inl rfl),hz (.inl rfl),zero_add,zero_add]
  · have t := g.at_root i
    exact ((g.rooted_eq ok Models.one hu hu t hx).plus
      (g.rooted_eq ok hu Models.one hu hx t)).plus (g.rooted_eq ok hu hu Models.one hx hx)

def packed (i j : Label) : Entry :=
  let t := point g.word i j
  ((split g i j).plus ((left g i j t).plus (left g j i t))).plus
    ((integer 2).times (g.zonal i j t))

theorem packed_eq (ok : validStore g.rows = true) (hb : g.empty = true)
    {i j : Label} (h : i < j) :
    Models pairLayout (packed g i j)
      (g.forms.pairPoly Zero i j ((segment g.word i j).affine 0)) :=
  have t := point_eq g.word i j
  have x := g.at_axis pairLayout h.ne 0
  (((split_eq g h.ne).plus ((left_eq g ok hb t x).plus
     (left_eq g ok hb t (g.swap x)))).plus
    (Models.two.times (g.zonal_eq ok i j t))).congr (by
      rw [Data.pairPoly,show plug (Zero i j) _ = 0 by simp [Zero,plug],sub_zero]
      simp only [line,add_assoc]
      rfl)

def quote (b : ℕ) := sum X₀ (signed 64 (Minor.prices b)) (2^60) 19

theorem quote_eq (b : ℕ) : Models pairLayout (quote b) (Minor.poly b) := by
  rw [quote,eq _ _ (by decide : 0 < (2:ℕ)^60) (by decide : 0 < X₀.den)]
  exact Minor.quote_eq pairLayout b

end Swift
end T22.Labelled.Seal.Marked
