import T22.LocalStrongCarry
import T22.LocalCubeKernel
import T22.MomentCube
import T22.LocalAngleAccurate

/-! One verified polynomial controls six ordered triples. Complete
coverage is checked on the graph code, including every three-cycle. -/
namespace T22.Strong.Surface
open Rank Rank.Labels CAP CAP.Enum
noncomputable section

variable {q s : ℕ} {L : Leaf} {i j k : Label}

theorem coverage (hc : covers q s = true) (hi : i < j) (hj : j < k)
    (hf : face q i j k = true) :
    ∃ r, r < 40 ∧ pick s r 0 = i ∧ pick s r 1 = j ∧ pick s r 2 = k :=
  have ht := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp
    ((allBelow_iff _ _).mp hc k k.isLt) j hj) i hi
  have e (a : Label) : vertex a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have hh := (Bool.or_eq_true_iff.mp ht).resolve_left (by simp only [e,hf]; decide)
  by
    by_contra! hn
    have he (r : ℕ) (hr : r < 40) :
        (!(Nat.beq (pick s r 0) i && Nat.beq (pick s r 1) j && Nat.beq (pick s r 2) k)) = true := by
      rw [Bool.not_eq_true',Bool.eq_false_iff]
      intro h
      rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at h
      exact hn r hr (Fin.ext h.1.1) (Fin.ext h.1.2) (Fin.ext h.2)
    have ha := (allBelow_iff _ 40).mpr he
    rw [ha] at hh
    contradiction

def Bound (L : Leaf) (q : ℕ) (i j k : Label) :=
  ∀ x ∈ Model.I, ∀ y ∈ Model.I, ∀ z ∈ Model.I,
    0 ≤ L.cell q i j k x y z + L.cell q j k i z x y + L.cell q k i j y z x

theorem cell_swap (L : Leaf) (q : ℕ) (i j k : Label) (x y z : ℝ) :
    L.cell q j i k x z y = L.cell q i j k x y z :=
  have he (l : Label) : face q j i l = face q i j l := by
    simp only [face,edge_swap q j i,Bool.and_assoc,Bool.and_comm (edge q j l) (edge q i l)]
  by simp only [Leaf.cell,sign,he,min_comm j i,max_comm j i,min_comm j.val i.val,max_comm j.val i.val,Leaf.share,angle,mul_comm y z,
       mul_comm (Real.sqrt (1-z^2)) (Real.sqrt (1-y^2))]

theorem Bound.rotate (h : Bound L q i j k) : Bound L q j k i :=
  fun x hx y hy z hz => by linarith only [h y hy z hz x hx]

theorem Bound.swap (h : Bound L q i j k) : Bound L q j i k :=
  fun x hx y hy z hz => by
    rw [cell_swap L q i j k x z y,cell_swap L q k i j z y x,cell_swap L q j k i y x z]
    linarith only [h x hx z hz y hy]

theorem face_swap (q : ℕ) (i j k : Label) : face q j i k = face q i j k := by
  simp only [face,edge_swap q j i,Bool.and_assoc,Bool.and_comm (edge q j k) (edge q i k)]

theorem complete_ordered (hc : covers q s = true) (h : Complete q s L)
    (hi : i < j) (hj : j < k) (hf : face q i j k = true) : Bound L q i j k :=
  let ⟨r,hr,ha,hb,hd⟩ := coverage hc hi hj hf
  let ⟨code,ht⟩ := h r hr
  have he : Bound L q (pick s r 0) (pick s r 1) (pick s r 2) :=
    fun x hx y hy z hz => Moment.Cube.check_sound Model.accurate Model.lower
      (t := (decode 64 code).1) ht x y z hx hy hz
  by rw [ha,hb,hd] at he; exact he

theorem complete_face (hc : covers q s = true) (h : Complete q s L)
    (hf : face q i j k = true) : Bound L q i j k :=
  have hm := Bool.and_eq_true_iff.mp hf
  have h₁ := Bool.and_eq_true_iff.mp hm.1
  have f₂ := (cyclic_face q i j k).symm.trans hf
  have f₃ := (cyclic_face q j k i).symm.trans f₂
  have f₄ := (face_swap q i j k).trans hf
  have f₅ := (cyclic_face q j i k).symm.trans f₄
  have f₆ := (cyclic_face q i k j).symm.trans f₅
  have e₁ := Price.different h₁.1
  have e₂ := Price.different h₁.2
  have e₃ := Price.different hm.2
  if a : i < j then
    if b : j < k then complete_ordered hc h a b hf
    else if c : i < k then (complete_ordered hc h c (lt_of_le_of_ne (le_of_not_gt b) (Ne.symm e₃)) f₅).rotate.rotate.swap
    else (complete_ordered hc h (lt_of_le_of_ne (le_of_not_gt c) (Ne.symm e₂)) a f₃).rotate
  else
    if b : i < k then (complete_ordered hc h (lt_of_le_of_ne (le_of_not_gt a) (Ne.symm e₁)) b f₄).swap
    else if c : j < k then (complete_ordered hc h c (lt_of_le_of_ne (le_of_not_gt b) (Ne.symm e₂)) f₂).rotate.rotate
    else (complete_ordered hc h (lt_of_le_of_ne (le_of_not_gt c) (Ne.symm e₃)) (lt_of_le_of_ne (le_of_not_gt a) (Ne.symm e₁)) f₆).rotate.swap

theorem all_cubes (hc : covers q s = true) (h : Complete q s L) : L.CubeCheck q :=
  fun _ _ _ hf => complete_face hc h hf

theorem tree_cubes (hc : covers q s = true) :
    ∀ t, (∀ L ∈ listing t, Complete q s L) → Strong.Tree.Cubes q t
  | .leaf L, h => all_cubes hc (h L (by simp [listing]))
  | .cut _ _ _ a b,h =>
    ⟨tree_cubes hc a (fun _ he => h _ (List.mem_append_left _ he)),
     tree_cubes hc b (fun _ he => h _ (List.mem_append_right _ he))⟩

theorem discharge {t : Strong.Tree} (h : ∃ f, covers q f = true ∧ Span q f t 0 (listing t).length) :
    Strong.Tree.Cubes q t :=
  let ⟨f,hf,hp⟩ := h
  tree_cubes hf t fun L hL =>
    let ⟨k,hk,e⟩ := List.mem_iff_getElem.mp hL
    have he : get t k = L := by simp [get,List.getD,hk,e]
    he ▸ hp k (Nat.zero_le k) (by simpa using hk)

end
end T22.Strong.Surface
