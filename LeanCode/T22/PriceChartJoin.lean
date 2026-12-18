import T22.PriceChartPart

/-! The three edge contributions are added in cyclic order.
When the first edge is inserted, its Delaunay price raises the
opposite angle coefficient and lowers the two other coefficients. -/
noncomputable section
namespace T22.Price.Chart
open Rank.Labels Strong CAP Replay
open Rank (Label)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def Part.merge (a b c : Part) (p q r : ℤ) : Tri.Weight where
  fixed := a.fixed + b.fixed + c.fixed
  a := a.axes
  b := b.axes
  c := c.axes
  d := ![p+a.diag-b.diag-c.diag,q-a.diag+b.diag-c.diag,r-a.diag-b.diag+c.diag,
    a.coords 0, a.coords 1, a.coords 2, b.coords 0, b.coords 1, b.coords 2,
    c.coords 0, c.coords 1, c.coords 2]

theorem Part.mixed (a b c : Part) (p q r : ℤ) (x y z : ℝ) :
    Tri.sum (a.merge b c p q r).d (Fit.value x y z) =
      hit a.coords (shape x z y 1) + hit b.coords (shape y x z 1) + hit c.coords (shape z y x 1) +
      ((p:ℝ)*angle x y z-a.diag*turn x z y) +
      ((q:ℝ)*angle y z x-b.diag*turn y x z) +
      ((r:ℝ)*angle z x y-c.diag*turn z y x) := by
  have split (v : Tri.Index → ℝ) :
      (∑ i, v i) = v 0+(v 1+(v 2+(v 3+(v 4+(v 5+(v 6+(v 7+(v 8+(v 9+(v 10+(v 11))))))))))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [Tri.sum,split]
  change ((p+a.diag-b.diag-c.diag : ℤ):ℝ)*angle x y z +
    (((q-a.diag+b.diag-c.diag : ℤ):ℝ)*angle y z x +
    (((r-a.diag-b.diag+c.diag : ℤ):ℝ)*angle z x y +
    (((a.coords 0 : ℤ):ℝ)*(shape x z y 1) 0 +
    (((a.coords 1 : ℤ):ℝ)*(shape x z y 1) 1 +
    (((a.coords 2 : ℤ):ℝ)*(shape x z y 1) 2 +
    (((b.coords 0 : ℤ):ℝ)*(shape y x z 1) 0 +
    (((b.coords 1 : ℤ):ℝ)*(shape y x z 1) 1 +
    (((b.coords 2 : ℤ):ℝ)*(shape y x z 1) 2 +
    (((c.coords 0 : ℤ):ℝ)*(shape z y x 1) 0 +
    (((c.coords 1 : ℤ):ℝ)*(shape z y x 1) 1 +
    (((c.coords 2 : ℤ):ℝ)*(shape z y x 1) 2))))))))))) = _
  simp only [hit,turn,Int.cast_add,Int.cast_sub,angle_rev x y z,angle_rev y z x,angle_rev z x y]
  ring

theorem Part.merge_eq (a b c : Part) (p q r : ℤ) (x y z : ℝ) :
    Tri.objective (a.merge b c p q r) x y z =
      (a.value x z y + 2^26 * p * angle x z y) +
      (b.value y x z + 2^26 * q * angle y x z) +
      (c.value z y x + 2^26 * r * angle z y x) := by
  rw [Tri.objective,Part.mixed]
  simp only [Part.value,merge,Int.cast_add,angle_rev x y z,angle_rev y z x,angle_rev z x y]
  ring

namespace Detail

def weight (d : Detail) (q : ℕ) (i j k : Label) (w : Bool) :=
  (d.part q j k i w false).merge (d.part q k i j false w) (d.part q i j k false w)
    (d.α i) (d.α j) (d.α k)

variable {q : ℕ} {i j k : Label}

theorem weight_eq (d : Detail) (hf : face q i j k = true) (w : Bool) (x y z : ℝ) :
    Tri.objective (d.weight q i j k w) x y z =
      2^56 * three d.plan q i j k w false false x y z :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using hf
  by
    rw [weight,Part.merge_eq,three]
    simp only [Bool.or_false,Bool.false_or,mul_add,d.calculate q (different jk),
      d.calculate q (different ik).symm,d.calculate q (different ij)]

def Certified (d : Detail) (q : ℕ) :=
  ∀ i j k, face q i j k = true → ∀ w, eligible q j k w → Tri.Valid (d.weight q i j k w) w

theorem shape_checks (hc : Fit.Accurate) {d : Detail} (h : d.Certified q) : AllShapes q d.plan :=
  fun i j k hf w ha x hx y hy z hz =>
    have e := Tri.on_box hc (h i j k hf w ha) x hx y hy z hz
    nonneg_of_mul_nonneg_right (by rw [d.weight_eq hf] at e; exact e) (by norm_num : (0:ℝ)<2^56)

end Detail
end T22.Price.Chart
