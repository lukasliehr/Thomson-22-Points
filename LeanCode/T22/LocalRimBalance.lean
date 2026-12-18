import T22.LocalRimSide

/-! Link the two incident faces of a mesh edge. On a contact edge
the two loss flags total the number of lost neighbors. On an
insertion the opposite angular weights and the two hinge charges have
nonnegative totals. A signed redistribution cancels exactly. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open Strong Moment Moment.Marked Finset Rank.Labels
open scoped RealInnerProductSpace

def around (q : ℕ) (i j : Label) (f : Label → ℝ) : ℝ :=
  ∑ k, if face q i j k then f k else 0

variable {q w : ℕ} {i j : Label} {Y : Config}

theorem around_sub (q : ℕ) (i j : Label) (g h : Label → ℝ) :
    around q i j (fun k => g k - h k) = around q i j g - around q i j h := by
  simp only [around,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem around_mul (q : ℕ) (i j : Label) (g : Label → ℝ) (x : ℝ) :
    around q i j (fun k => x*g k) = x*around q i j g := by
  simp only [around,mul_sum]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem around_const (s : Setup Y q w) (e : edge q i j = true) (x : ℝ) :
    around q i j (fun _ => x) = 2*x := by
  rw [around,← sum_filter,sum_const,common_faces s.s.toValidCounts i j e]
  simp

theorem around_lost (Y : Config) (e : edge q i j = true) :
    around q i j (fun k => ((hit ⟪Y i,Y k⟫ ⟪Y j,Y k⟫).toNat:ℝ)) =
      Price.lost q (Price.actual Y q) i j := by
  have he (k : Label) :
      (if face q i j k then ((hit ⟪Y i,Y k⟫ ⟪Y j,Y k⟫).toNat:ℝ) else 0) =
      if k ∈ Price.lostSet q (Price.actual Y q) i j then (1:ℝ) else 0 := by
    simp only [face,e,Bool.true_and,Bool.and_eq_true,hit,Price.mem_lost,Price.touches,
      Price.inserted,Rank.edge_swap q k i,Rank.edge_swap q k j,real_inner_comm (Y i) (Y k),
      real_inner_comm (Y j) (Y k)]
    by_cases a : edge q i k = true
    · by_cases b : edge q j k = true
      · simp only [a,b,true_and,if_true]
        split <;> simp_all
      · simp [b]
    · simp [a]
  simp only [around,he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Price.lost]
  simp

theorem around_fee (s : Setup Y q w) (h : i < j) (e : edge q i j = true)
    (hc : 0.475 ≤ ⟪Y i,Y j⟫) (B : Border) :
    0 ≤ around q i j (fun k => contactFee B (hit ⟪Y i,Y k⟫ ⟪Y j,Y k⟫) ⟪Y i,Y j⟫) := by
  let x := ⟪Y i,Y j⟫
  let A := lossVal B.lowA B.highA x
  let C := lossVal B.lowB B.highB x
  let n := (Price.lost q (Price.actual Y q) i j:ℝ)
  have h₁ := linear_nonneg s h e true
  have h₂ := linear_nonneg s h e false
  simp only [linear,hc,if_true,Bool.false_eq_true,if_false] at h₁ h₂
  have hx : x ∈ Set.Icc (0.475:ℝ) 0.795 := ⟨hc,s.s.cap _ _ h.ne⟩
  have ha : 0 ≤ (x-(0.475+0.040*n))*A := mul_nonneg h₁ (loss_nn _ _ hx)
  have hb : 0 ≤ (x-(0.404+0.111*n))*C := mul_nonneg h₂ (loss_nn _ _ hx)
  let L := fun k => ((hit ⟪Y i,Y k⟫ ⟪Y j,Y k⟫).toNat:ℝ)
  let u := (x-0.475)/2*A + (x-0.404)/2*C
  let v := 0.040*A+0.111*C
  have he (k : Label) : contactFee B (hit ⟪Y i,Y k⟫ ⟪Y j,Y k⟫) x = u - v*L k := by
    dsimp only [contactFee,u,v,A,C,L]; ring
  change 0 ≤ around q i j (fun k => contactFee B (hit ⟪Y i,Y k⟫ ⟪Y j,Y k⟫) x)
  simp only [he,around_sub,around_const s e,around_mul]
  have en : around q i j L = n := around_lost Y e
  rw [en]; dsimp only [u,v]; linarith only [ha,hb]

namespace Extra

theorem rim_sum (s : Setup Y q w) (e : edge q i j = true)
    (h : ⟪Y i,Y j⟫ < 0.475) (B : Border) :
    0 ≤ around q i j (rimCharge B Y i j) := by
  let ⟨k,l,hne,eq⟩ := card_eq_two.mp (common_faces s.s.toValidCounts i j e)
  have hk : face q i j k = true := (mem_filter.mp
    (show k ∈ univ.filter (fun a => face q i j a = true) from eq.symm ▸ (by simp : k ∈ ({k,l}:Finset Label)))).2
  have hl : face q i j l = true := (mem_filter.mp
    (show l ∈ univ.filter (fun a => face q i j a = true) from eq.symm ▸ (by simp : l ∈ ({k,l}:Finset Label)))).2
  have b := Rim.paired s.s s.c.gaps s.f hk hl hne h
  have hd := Price.Chart.delaunay s.s s.f e h
  rw [around,← sum_filter,eq,sum_pair hne]
  rw [← sum_filter,eq,sum_pair hne] at hd
  have hc := B.coeff_nn b.first.ab
  simp only [rimCharge]
  linarith only [mul_nonneg (wt_nn B.delaunay) hd, mul_nonneg hc b.degree2,
    mul_nonneg (wt_nn B.quartic) b.degree4]

theorem edge_bound (E : Extra) (s : Setup Y q w) (hij : i < j) :
    around q i j (E.edgeTerm q w Y i j) ≤ E.transfer.price w Y q i j := by
  by_cases e : edge q i j = true
  · by_cases h : ⟪Y i,Y j⟫ < 0.475
    · have hb := rim_sum s e h (E.rim i j)
      let u := (segment w i j).coord ⟪Y i,Y j⟫
      let H := Transfer.value (E.offset i j) u
      have hz : around q i j (fun k => sign q i j k * H) = 0 := by
        simpa only [around,sum_mul,ite_mul,zero_mul] using congrArg (· * H) (cancel_sign q i j)
      unfold edgeTerm
      simp only [h,if_true,Transfer.price,e,Transfer.atEdge,decide_true,
        around_sub,around_const s e]
      rw [hz]; linarith only [hb]
    · have hb := around_fee s hij e (le_of_not_gt h) (E.rim i j)
      let u := (segment w i j).coord ⟪Y i,Y j⟫
      let V := Transfer.value (E.transfer.lost i j) u
      have hh (b : Bool) : (if b then V else 0) = V * (b.toNat:ℝ) := by cases b <;> simp
      unfold edgeTerm
      simp only [h,if_false,Transfer.price,e,if_true,Transfer.atEdge,decide_false,
        Bool.false_eq_true,around_sub]
      rw [show (fun k => if hit ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ then V else 0) =
        (fun k => V * ((hit ⟪Y i,Y k⟫ ⟪Y j,Y k⟫).toNat:ℝ)) from funext fun _ => hh _,
        around_mul,around_lost Y e]
      change V*_ - _ ≤ _*V
      linarith only [hb]
  · simp [Transfer.price,e,around,face]

end Extra
end T22.Labelled.Seal.Marked
