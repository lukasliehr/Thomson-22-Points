import T22.RefOrbitMode

noncomputable section
namespace T22.WeakOrbit
open Labelled Labelled.Kronecker Entry Finset
open CAP.Wsos (Params)

def NN (P : Params) (x : Vector3) (u : Entry) := ∃ a, At P x u a ∧ 0 ≤ a

namespace NN
variable {P : Params} {x : Vector3} {u v : Entry}
theorem one : NN P x (integer 1) := ⟨_,At.one,zero_le_one⟩
theorem plus (hu : NN P x u) (hv : NN P x v) : NN P x (u.plus v) :=
  let ⟨_,h,h₀⟩ := hu
  let ⟨_,g,g₀⟩ := hv
  ⟨_,h.plus g,add_nonneg h₀ g₀⟩
theorem times (hu : NN P x u) (hv : NN P x v) : NN P x (u.times v) :=
  let ⟨_,h,h₀⟩ := hu
  let ⟨_,g,g₀⟩ := hv
  ⟨_,h.times g,mul_nonneg h₀ g₀⟩
theorem total {α : Type} (l : List α) {f : α → Entry} (h : ∀ i ∈ l, NN P x (f i)) :
    NN P x (collect l f) := by
  induction l with
  | nil => exact ⟨_,At.zero,le_rfl⟩
  | cons i l ih => exact (h i List.mem_cons_self).plus (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

end NN

theorem det_at {P : Params} {x : Vector3} {u v w : Entry} {a b c : ℝ}
    (ha : At P x u a) (hb : At P x v b) (hc : At P x w c) :
    At P x (det u v w) (1+2*a*b*c-a^2-b^2-c^2) :=
  ((((At.one.plus (((At.two.times ha).times hb).times hc)).minus (ha.power 2)).minus
    (hb.power 2)).minus (hc.power 2))

def normalize (t : ℝ) := 1000000 / 332511 * t - 667489 / 332511

theorem norm_at {P : Params} {x : Vector3} {u : Entry} {a : ℝ} (ha : At P x u a) :
    At P x (Local.tilt u) (normalize a) :=
  (((At.rat 1000000 332511 (by decide)).times ha).minus (At.rat 667489 332511 (by decide))).cong
    (by norm_num [normalize])

theorem shifted {a b c : ℝ} (h : 0 ≤ Rank.Sides.det (0.817^2) a b c) :
    0 ≤ 1 + 2*normalize a*normalize b*normalize c -
      normalize a ^ 2 - normalize b ^ 2 - normalize c ^ 2 :=
  have he : 1 + 2*normalize a*normalize b*normalize c -
      normalize a ^ 2 - normalize b ^ 2 - normalize c ^ 2 =
      (1000000/332511:ℝ)^3 * Rank.Sides.det (0.817^2) a b c :=
    by unfold normalize Rank.Sides.det; ring
  (mul_nonneg (by positivity) h).trans_eq he.symm

namespace Local
variable {Y : Config} {k : Fin 4} {g : Chart} {r : Local} {p : Option Axis}

theorem basic_weight (h : Live k Y) (hmode : Mode Y r.point p)
    (hx : Cube (vector g.word Y r.point)) (n : ℕ)
    (hc : face r.point = true ∨ n < 7 ∨ n = 8 ∨ n = 9) :
    NN g.layout.p (vector g.word Y r.point) (r.weight g p n) := by
  let i := Fin.ofNat 3 (n/2)
  have hi := abs_le.mp (hx i)
  let x := vector g.word Y r.point
  have H := r.product_at g Y
  unfold weight
  dsimp only
  split
  · split
    · exact ⟨_,At.one.plus (At.axis i),by change 0 ≤ 1 + x i; unfold x; linarith only [hi.1]⟩
    · exact ⟨_,At.one.minus (At.axis i),sub_nonneg.mpr hi.2⟩
  split
  · exact ⟨_,det_at (H 0) (H 1) (H 2),Labelled.gram_nonneg
      (h.s.minimal.1.2 r.point.1) (h.s.minimal.1.2 r.point.2.1) (h.s.minimal.1.2 r.point.2.2)⟩
  split
  · have hf : face r.point = true := hc.resolve_right (by omega)
    exact ⟨_,det_at (norm_at (H 0)) (norm_at (H 1)) (norm_at (H 2)),
      shifted (Moment.Solid.shifted h.s hf)⟩
  split
  · exact NN.one
  have hf : face r.point = true := hc.resolve_right (by omega)
  let lo := if p = none then 475000 else if p = some i then 334978 else 515000
  let top := if p = some i then 475000 else 795000
  have hl : (lo:ℝ)/1000000 ≤ t Y (side r.point i) := (hmode.bounds hf i).1
  have hu : t Y (side r.point i) ≤ (top:ℝ)/1000000 := (hmode.bounds hf i).2
  have ratio (m : ℕ) : At g.layout.p x (rat m 1000000) ((m:ℝ)/1000000) :=
    (At.rat _ _ (by decide)).cong (by norm_num)
  have rl : (lo : ℤ) = (if p = none then 475000 else if p = some i then 334978 else 515000 : ℤ) := by simp [lo]
  have rt : (top : ℤ) = (if p = some i then 475000 else 795000 : ℤ) := by simp [top]
  have l' := ratio lo
  have t' := ratio top
  rw [rl] at l'
  rw [rt] at t'
  apply NN.times (u := integer 4) ⟨_,At.integer 4,by positivity⟩
  split
  · exact ⟨_,(H i).minus l',sub_nonneg.mpr hl⟩
  · exact ⟨_,t'.minus (H i),sub_nonneg.mpr hu⟩

theorem positive (h : Live k Y) (hmode : Mode Y r.point p)
    (hx : Cube (vector g.word Y r.point)) (hc : r.clean = true) :
    NN g.layout.p (vector g.word Y r.point) (r.sumSquares g p r.base) ∧
    NN g.layout.p (vector g.word Y r.point) (r.sumSquares g p (r.part p)) :=
  have all (l : List Gen) (hl : ∀ w ∈ l, w ∈ r.base ++ r.part p) :
      NN g.layout.p (vector g.word Y r.point) (r.sumSquares g p l) :=
    NN.total l fun b hb =>
      have hv : face r.point = true ∨ b.1 < 7 ∨ b.1 = 8 ∨ b.1 = 9 :=
        if h : face r.point = true then .inl h else
          let he := (Bool.or_eq_true _ _ |>.mp hc).resolve_left h
          let hz := (Bool.and_eq_true_iff.mp he).1
          have hm : b ∈ r.base ++ r.part none := (hmode.valid.resolve_left h) ▸ hl b hb
          .inr (of_decide_eq_true (List.all_eq_true.mp hz b hm))
      (basic_weight h hmode hx _ hv).times (b.2.positive g.layout _)
  ⟨all _ (fun _ h => List.mem_append.mpr (.inl h)),all _ (fun _ h => List.mem_append.mpr (.inr h))⟩

end Local
end T22.WeakOrbit
