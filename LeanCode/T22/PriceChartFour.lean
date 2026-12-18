import T22.PriceChartCost

/-! Rotating the edge order costs no extra boxes. Repeated permutations
can be removed by reversing the incident vertices of a directed edge. -/
noncomputable section
namespace T22.Price.Chart
open Finset Rank.Labels Strong
open Rank (Label)
open Rank.Star (Marking)
open scoped Classical

variable {q : ℕ} {W : Marking} {i j k : Label} {p : Plan} {x y z : ℝ}

theorem angle_rev (x y z : ℝ) : angle x z y = angle x y z :=
  by rw [angle,angle,mul_comm z y,mul_comm (Real.sqrt (1-z^2))]

theorem pay_rev (q : ℕ) (p : Plan) (i j k : Label) (a r : Bool) (x y z : ℝ) :
    pay p q j i k a r x z y = pay p q i j k a r x y z :=
  by rw [pay,pay,angle_rev x y z,add_comm (side p q j i k a r x z y)]

theorem three_rev (q : ℕ) (p : Plan) (i j k : Label) (a b c : Bool) (x y z : ℝ) :
    three p q i k j a c b x z y = three p q i j k a b c x y z := by
  rw [three,three,pay_rev q p j k i,pay_rev q p i j k,pay_rev q p k i j,
    Bool.or_comm c b,Bool.or_comm b a,Bool.or_comm a c]
  ring

theorem tested (h : AllShapes q p) (hf : face q i j k = true)
    (a b c : Bool) (e : Pattern q i j k c b a)
    (hx : x ∈ box a (c || b)) (hy : y ∈ box b (c || a)) (hz : z ∈ box c (b || a)) :
    0 ≤ three p q i j k a b c x y z :=
  have r := (cyclic_face q i j k).symm.trans hf
  have u := (cyclic_face q j k i).symm.trans r
  have n := e.one
  by
    cases a <;> cases b <;> cases c <;> try contradiction
    · exact h _ _ _ hf false e.third x hx y hy z hz
    · rw [rotate,rotate]; exact h _ _ _ u true e.first z hz x hx y hy
    · rw [rotate]; exact h _ _ _ r true (fun a => (e.second a).symm) y hy z hz x hx
    · exact h _ _ _ hf true e.third x hx y hy z hz

theorem AllShapes.triangles (h : AllShapes q p) (hw : Possible q W) : TriangleChecks p q W :=
  fun i j k hf z y x hz hy hx =>
    have r := (cyclic_face q i j k).symm.trans hf
    have ht := hw.cell hf hz
    have hu := hw.cell r hx
    have hv := hw.cell ((cyclic_face _ _ _ _).trans (reverse_face r)) hy
    by
      rw [← three_eq hw hf]
      rw [mark_rev hw j i,mark_rev hw k i] at hu
      rw [mark_rev hw k j] at hv
      exact tested h hf _ _ _ (hw.pattern hf) hu hv ht

theorem close (h : AllShapes q p) (ho : Outer q p) (hc : Correct q p)
    (hs : StarCheck q p.sheet) (ht : ceiling < p.budget) : Cell.Closed q Cell.start :=
  .accept (p := p) ⟨hc,hs.positive,fun _ hw i => hs.lower i _ (hw.1.localChoice i),
    fun _ hw i j k hface z _ y _ x _ => h.triangles hw.1 i j k hface z y x,
    fun _ hw _ _ lt e _ _ hfit => nonedge ho hw.1 lt e hfit, ht⟩

end T22.Price.Chart
