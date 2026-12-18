import T22.PriceChartStatus
import T22.ParamOuter

/-! Use the same charge and choice of sign as in the geometric fee.
In (x,y,z) the first edge is opposite the first vertex. The prescribed
weak coordinate, when present, is rotated to the first place. -/
noncomputable section
namespace T22.Price.Chart
open Finset Rank.Labels Strong
open Rank (Label)
open Rank.Star (Marking)
open scoped Classical

def side (p : Plan) (q : ℕ) (i j k : Label) (a r : Bool) (x y z : ℝ) :=
  if i < j then
    chargeAt p i j x -
    (if a then p.sheet.prices.arc i j + p.sheet.prices.arc j i else 0) -
    p.sheet.pairLo i j - 2 * (if r then p.sheet.prices.loss i j else 0) +
    p.faceLink i j k x y z + sign q i j k * p.transfer i j x a -
    (if a then p.β i j else 0) * turn x y z
  else 0

def pay (p : Plan) (q : ℕ) (i j k : Label) (a r : Bool) (x y z : ℝ) :=
  side p q i j k a r x y z + side p q j i k a r x z y + p.α k * angle x y z

def three (p : Plan) (q : ℕ) (i j k : Label) (a b c : Bool) (x y z : ℝ) :=
  pay p q j k i a (b || c) x z y +
  pay p q k i j b (c || a) y x z +
  pay p q i j k c (a || b) z y x

def ShapeCheck (q : ℕ) (p : Plan) (i j k : Label) (a : Bool) :=
  ∀ x ∈ box a false, ∀ y ∈ box false a, ∀ z ∈ box false a,
    0 ≤ three p q i j k a false false x y z

def AllShapes (q : ℕ) (p : Plan) :=
  ∀ i j k, face q i j k = true → ∀ a, eligible q j k a → ShapeCheck q p i j k a

variable {q : ℕ} {W : Marking} {i j k : Label} {p : Plan} {x y z : ℝ}

theorem reverse_face (h : face q i j k = true) : face q j i k = true := by
  simpa only [face,Rank.edge_swap q j i,Bool.and_assoc,Bool.and_comm (edge q j k)] using h

theorem side_eq (hw : Possible q W) (hf : face q i j k = true) (x y z : ℝ) :
    localRaw p q W i j k x y z =
      side p q i j k (mark W i j) (mark W i k || mark W j k) x y z :=
  have h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).2
  have h2 := (Bool.and_eq_true_iff.mp hf).2
  have ht : touches q k (W k) i j ↔ (mark W i k || mark W j k) = true :=
    by simp only [touches,Rank.edge_swap q k i,Rank.edge_swap q k j,h1,h2,true_and,
      Bool.or_eq_true,marked,hw.symmetric k i,hw.symmetric k j]
  have ha :
      Price.directed W p.sheet.prices i j + Price.directed W p.sheet.prices j i =
        if mark W i j then p.sheet.prices.arc i j + p.sheet.prices.arc j i else 0 := by
    by_cases e : j ∈ W i <;> simp [Price.directed,mark,← hw.symmetric i j,e]
  by
    simp only [localRaw,ha,due,ht,side,mark,decide_eq_true_eq]
    rfl

theorem pay_eq (hw : Possible q W) (hf : face q i j k = true) (x y z : ℝ) :
    localFee p q W i j k x y z =
      pay p q i j k (mark W i j) (mark W i k || mark W j k) x y z := by
  rw [localFee,side_eq hw hf,side_eq hw (reverse_face hf),mark_rev hw j i,
    Bool.or_comm (mark W j k),pay]

theorem three_eq (hw : Possible q W) (hf : face q i j k = true) (x y z : ℝ) :
    three p q i j k (mark W j k) (mark W i k) (mark W i j) x y z =
      localFee p q W i j k z y x + localFee p q W j k i x z y +
        localFee p q W k i j y x z :=
  have a := (cyclic_face q i j k).symm.trans hf
  have b := (cyclic_face q j k i).symm.trans a
  by
    rw [three,pay_eq hw hf,pay_eq hw a,pay_eq hw b,mark_rev hw k i,mark_rev hw j i,
      mark_rev hw k j]
    simp only [Bool.or_comm (mark W i j) (mark W i k),
      Bool.or_comm (mark W i k) (mark W j k),Bool.or_comm (mark W j k) (mark W i j)]
    ring

theorem rotate (q : ℕ) (p : Plan) (i j k : Label) (a b c : Bool) (x y z : ℝ) :
    three p q i j k a b c x y z = three p q j k i b c a y z x := by
  unfold three
  ring

theorem nonedge (h : Outer q p) (hw : Possible q W) (lt : i < j)
    (e : edge q i j = false) (ht : fits q W i j x) :
    p.subsidy q i j x ≤
      2 * (chargeAt p i j x - rebate q W p.sheet.prices i j - p.sheet.pairLo i j) :=
  have ht₁ : j ∉ W i := fun hm =>
    Bool.false_ne_true (e.symm.trans (mem_filter.mp ((hw.localChoice i).1 hm)).2)
  have ht₂ : i ∉ W j := mt (hw.symmetric i j).mpr ht₁
  have eq : Price.correction p.sheet.prices i j (select q W i j) = rebate q W p.sheet.prices i j :=
    by simp [Price.correction,select,rebate,Price.directed,ht₁,ht₂]
  by simpa only [eq] using h i j lt e _ (hw.simple i j lt) x ht

end T22.Price.Chart
