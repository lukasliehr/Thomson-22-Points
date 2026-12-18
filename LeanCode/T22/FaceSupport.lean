import T22.FaceAxes
import T22.FacePlane
import T22.FaceData

/-!
# Direct certification of all exposed pairs and triangles

A common supporting functional can attain its maximum only along a
clique of the verified adjacency graph. The converse for edges and
triangles uses explicit linear functionals. This avoids any appeal to
Euler's formula or to a combinatorial model for the convex hull.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace T22.Face

set_option maxHeartbeats 800000

theorem expose {x : Config} {s : Finset Label} {n : ℕ}
    (hn : s.card = n) (hs : s.Nonempty) (v : V) (c : ℝ) (hc : 0 < c)
    (he : ∀ i ∈ s, ⟪v,x i⟫ = c) (hl : ∀ i ∉ s, ⟪v,x i⟫ < c) :
    s ∈ supportSets x n :=
  have hv : v ≠ 0 := fun hv =>
    have ⟨i, hi⟩ := hs
    have hi' := he i hi
    hc.ne (by simpa [hv] using hi')
  ⟨hn, v, c, hv, fun i =>
    if h : i ∈ s then ⟨(he i h).le, iff_of_true h (he i h)⟩
    else ⟨(hl i h).le, iff_of_false h (hl i h).ne⟩⟩

variable {x : Config} (hc : ∀ i, Cell (x i) (table i))

include hc in
theorem expose_pair (hu : ∀ i, ‖x i‖ = 1) (i j : Label) (hij : i ≠ j)
    (he : edge i j = true) : ({i,j} : Finset Label) ∈ supportSets x 2 :=
  have hp := ((pair_bounds hc i j hij).1 he).1
  have hself (k) : ⟪x k, x k⟫ = 1 := by simp [hu]
  expose (by simp [hij]) (by simp) (x i + x j) (1 + ⟪x i,x j⟫) (by linarith)
    (fun k hk =>
      have h : k = i ∨ k = j := by simpa using hk
      h.elim
        (fun e => by rw [e, inner_add_left, hself, real_inner_comm (x j) (x i)])
        (fun e => by rw [e, inner_add_left, hself, add_comm]))
    (fun k hk =>
      have h : k ≠ i ∧ k ≠ j := by simpa using hk
      have h1 := right_bound hc i k h.1.symm
      have h2 := right_bound hc j k h.2.symm
      calc
        _ = ⟪x i,x k⟫ + ⟪x j,x k⟫ := inner_add_left _ _ _
        _ < _ := by linarith only [h1,h2,hp])

include hc in
theorem expose_tri (a b c : Label) (hn : ({a,b,c} : Finset Label).card = 3)
    (hf : planeTest a b c = true) : ({a,b,c} : Finset Label) ∈ supportSets x 3 :=
  have h₁ := (Bool.and_eq_true_iff.mp hf).1
  have h₂ := (Bool.and_eq_true_iff.mp hf).2
  let v := vec (x b) (x c) + vec (x c) (x a) + vec (x a) (x b)
  have hs (i : Label) : ⟪v,x i⟫ = det (x i) (x b) (x c) +
      det (x i) (x c) (x a) + det (x i) (x a) (x b) := by
    simp only [v,inner_add_left,cross_dot]
  expose hn (by simp) v _ (det_pos hc a b c (of_decide_eq_true h₁))
    (fun i hi =>
      have h : i = a ∨ i = b ∨ i = c := by simpa using hi
      (hs i).trans <| h.elim
        (fun e => e.symm ▸ det_left (x a) (x b) (x c))
        (fun h' => h'.elim
          (fun e => e.symm ▸ det_mid (x a) (x b) (x c))
          (fun e => e.symm ▸ det_right (x a) (x b) (x c))))
    (fun i hi =>
      have h : ¬ (i = a ∨ i = b ∨ i = c) := by simpa using hi
      have hk := allLabels_of h₂ i
      (hs i).trans_lt (facet_gap hc a b c i (by simpa [h] using hk)))

include hc in
theorem exclusion (i j a b c : Label)
    (hex : excludes i j a b c = true)
    {v : V} {h : ℝ} (hh : 0 < h) (hs : ∀ k, ⟪v,x k⟫ ≤ h)
    (hi : ⟪v,x i⟫ = h) (hj : ⟪v,x j⟫ = h) : False :=
  have h' := of_decide_eq_true (show decide _ = true from hex)
  exclude_pair v (x i) (x j) (x a) (x b) (x c) h hh (hs a) (hs b) (hs c)
    hi hj (weighted_det_pos hc i j b c h'.1)
    (weighted_det_pos hc i j c a h'.2.1)
    (weighted_det_pos hc i j a b h'.2.2.1)
    (weighted_gap hc i j a b c h'.2.2.2)

include hc in
theorem common_max {v : V} {h : ℝ} (hh : 0 < h) (hs : ∀ k, ⟪v,x k⟫ ≤ h)
    {i j : Label} (hi : ⟪v,x i⟫ = h) (hj : ⟪v,x j⟫ = h) (hne : i ≠ j) : edge i j = true :=
  Bool.eq_true_of_not_eq_false fun hf =>
    (lt_or_gt_of_ne hne).elim
      (fun hij => exclusion hc i j _ _ _ (excludes_ok hij hf) hh hs hi hj)
      (fun hji => exclusion hc j i _ _ _ (excludes_ok hji ((edge_symm j i).trans hf)) hh hs hj hi)

theorem support_clique {t : ℝ}
    (ht : t ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000))
    {s : Finset Label} {n : ℕ} (hs : s ∈ supportSets (P t) n)
    {i j : Label} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) : edge i j = true :=
  have ⟨_, _, _, hv, hmax⟩ := hs
  have hle := fun k => (hmax k).1
  common_max (cells ht) (positive_support hv hle) hle
    ((hmax i).2.mp hi) ((hmax j).2.mp hj) hne

end T22.Face

