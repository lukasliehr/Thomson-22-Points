import T22.FacePairAngle

/-! Every nine-spoke pattern costs strictly more than one full turn.
The count and orientation are inherited from the certified atlas. -/
noncomputable section
open Real Finset T22.DrawingCounts
open scoped RealInnerProductSpace Classical
namespace T22.Drawing
namespace Filter.Wheel
variable {Y : Config} {T : Atlas} {k : Label} {q : ℕ}
  (s : Wheel T k)
  (he : Eligible T q) (hc : Certified Y T q)

include he hc in
theorem doubled (i : I) (a : s.w Y (i-1) = true) (b : s.w Y (i+1) = true) :
    0.626 ≤ s.u Y i :=
  (sharp2 he hc (s.edge i) (s.edge (i-1)) (s.prev i).b.edge
    (s.edge (i+1)) (he.sphere.rev (s.sector i).b.edge)
    (s.injective.ne ((by decide : ∀ j : I, j-1 ≠ j+1) i)) (s.weak a) (s.weak b)).le

include he hc in
theorem billed (ha : admissible Y) (sg : Signed Y T) (pol : Polar Y s)
    (hw : legal (s.w Y)) (i : I) :
    price (s.w Y) (s.u Y) i ≤ block (s.w Y) (s.θ Y) i :=
  if w : s.w Y i then
    have base : 1.3606 ≤ s.θ Y (i-1) + s.θ Y i :=
      by simpa only [θ,sub_add_cancel] using paired ha he hc sg (s.prev i) (s.sector i) (s.weak w)
    inserted_cost hw w (s.qGap he hc pol i w) base
      (fun l => s.doubled he hc (i-1)
        (by rw [show i-1-1 = i-2 from (by decide : ∀ i : I, i-1-1 = i-2) i];exact l)
        (by rw [sub_add_cancel]; exact w))
      (fun r => s.doubled he hc (i+1)
        (by rw [add_sub_cancel_right];exact w)
        (by rw [plus i];exact r))
  else if wn : s.w Y (i+1) then skipped_cost hw wn
  else
    have a := Bool.eq_false_iff.mpr w
    have b := Bool.eq_false_iff.mpr wn
    strong_cost a b (s.triangle_gap he hc pol a b)
      (fun l => (sharp he hc (s.edge i) (s.edge (i-1)) (s.prev i).b.edge (s.weak l)).le)
      (fun r => (sharp he hc (s.edge (i+1)) (s.edge (i+1+1))
        (he.sphere.rev (s.sector (i+1)).b.edge) (s.weak (by rw [plus i];exact r))).le)

end Filter.Wheel

theorem degree8 {Y : Config} {T : Atlas} {q : ℕ} (h : Census.State Y q)
    (he : Eligible T q) (hc : Certified Y T q) (hb : Budget Y T) (sg : Signed Y T)
    (k : Label) : T.degree k ≤ 8 :=
  have prev := degree9 h.minimal.1 he hc hb k
  le_of_not_gt fun gt =>
    have hd : T.degree k = 9 := by omega
    have ⟨s⟩ := Filter.wheel he hd
    have hw := s.legal_labels he hc hb hd
    have ⟨pr⟩ := s.polar h he sg
    Filter.infeasible hw (s.u Y) (s.θ Y) pr.total (s.billed he hc h.minimal.1 sg pr hw)

end T22.Drawing
