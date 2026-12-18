import T22.PriceChartBudget

/-! Sort each unmarked face once, or the two ends of the weak edge
for each permitted insertion. The same bound applies to all label orders. -/
noncomputable section
namespace T22.Price.Chart
open Strong Rank.Labels
open Rank (Label)

variable {q : ℕ} {p : Plan} {d : Detail} {i j k : Label} {w : Bool}

theorem flip_face (hf : face q i j k = true) : face q i k j = true :=
  (cyclic_face q i k j).trans (reverse_face ((cyclic_face q i j k).symm.trans hf))

theorem flipped (h : ShapeCheck q p i k j w) : ShapeCheck q p i j k w :=
  fun x hx y hy z hz => by rw [← three_rev]; exact h x hx z hz y hy

theorem rotated (h : ShapeCheck q p j k i false) : ShapeCheck q p i j k false :=
  fun x hx y hy z hz => by rw [rotate]; exact h y hy z hz x hx

def Ordered (d : Detail) (q : ℕ) :=
  ∀ i j k, j < k → face q i j k = true → ∀ w, eligible q j k w → (w = false → i < j) →
    Tri.Valid (d.weight q i j k w) w

theorem Ordered.part (hc : Fit.Accurate) (h : Ordered d q)
    (lt : j < k) (hf : face q i j k = true)
    (e : eligible q j k w) (v : w = false → i < j) : ShapeCheck q d.plan i j k w :=
  fun x hx y hy z hz =>
    have r := Tri.on_box hc (h i j k lt hf w e v) x hx y hy z hz
    nonneg_of_mul_nonneg_right (by rw [d.weight_eq hf] at r; exact r) (by norm_num : (0:ℝ)<2^56)

theorem Ordered.plain (hc : Fit.Accurate) (h : Ordered d q)
    (hf : face q i j k = true) : ShapeCheck q d.plan i j k false :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using hf
  have r := (cyclic_face q i j k).symm.trans hf
  have u := (cyclic_face q j k i).symm.trans r
  have ok {a b c : Label} (lt : a < b) (gt : b < c) (e : face q a b c = true) :
      ShapeCheck q d.plan a b c false := h.part hc gt e (fun f => Bool.false_ne_true f |>.elim) (fun _ => lt)
  (lt_or_gt_of_ne (different ij)).elim
    (fun l => (lt_or_gt_of_ne (different jk)).elim
      (fun m => ok l m hf)
      (fun m => (lt_or_gt_of_ne (different ik)).elim
        (fun n => flipped (ok n m (flip_face hf)))
        (fun n => rotated (rotated (ok n l u)))))
    (fun l => (lt_or_gt_of_ne (different ik)).elim
      (fun m => rotated (flipped (ok l m (flip_face r))))
      (fun m => (lt_or_gt_of_ne (different jk)).elim
        (fun n => rotated (ok n m r))
        (fun n => rotated (rotated (flipped (ok n l (flip_face u)))))))

theorem Ordered.all (hc : Fit.Accurate) (h : Ordered d q) : AllShapes q d.plan :=
  fun i j k hf w he =>
    if e : w = false then e.symm ▸ h.plain hc hf
    else
      have ne := different (Bool.and_eq_true_iff.mp hf).2
      (lt_or_gt_of_ne ne).elim
        (fun l => h.part hc l hf he (fun x => (e x).elim))
        (fun l => flipped (h.part hc l (flip_face hf) (fun x => (he x).symm) (fun x => (e x).elim)))

theorem complete {addr : ℕ} (hc : Fit.Accurate) (paid : d.valid q addr = true) (h : Ordered d q) :
    Cell.Closed q Cell.start := Detail.accepted paid (h.all hc)

end T22.Price.Chart
#print axioms T22.Price.Chart.complete
