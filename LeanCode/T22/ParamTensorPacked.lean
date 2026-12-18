import T22.ParamTensorExpand

/-! The mass check excludes spill between neighboring biased coefficients.
After decoding we may therefore submit this exact panel to subdivision. -/
noncomputable section
namespace T22.Price.Chart.Tri
open CAP Finset
open Batch (mass seq_add seq_const seq_toNat)
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16000
namespace Patch

theorem edge_size {w r : Bool} {i : ℕ} (hi : i < Fit.count w r)
    (a : Input) (k : Index) : |Edge.column w r i k a| ≤ 2^28 := by
  have hp : 6*Edge.index w r i+a.val < 156 := by
    cases w <;> cases r <;> norm_num [Fit.count,Edge.index] at * <;> omega
  have h : slot 64 (Edge.word k) (6*Edge.index w r i+a.val) < 2^29 :=
    (Batch.coefficients k).2 ⟨_,hp⟩
  rw [Edge.column,abs_le]
  omega

variable {w : Bool} {g : Weight} {i j k : ℕ}

theorem joint_size (hi : i < Fit.count w false) (hj : j < Fit.count false w)
    (hk : k < Fit.count false w) (a b c : Input) (r : Index) :
    |Fit.tensor w i j k a b c r| ≤ 2^28 := by
  have hn := Affine.addr_lt w i j k hi hj hk
  have h : slot 64 (Affine.raw w r (Affine.addr w i j k)) (36*a.val+6*b.val+c.val) < 2^29 :=
    Affine.narrow (x := Affine.raw w r (Affine.addr w i j k))
      (by exact slot_lt _ _ _) (Affine.accepted hn r) _ (by omega)
  rw [Affine.raw_eq] at h
  rw [Fit.tensor,abs_le]
  omega

theorem terms_size (v : Vec) (t : Tensor Vec) (a b c : Input)
    (h : ∀ r, |t a b c r| ≤ 2^28) :
    |terms v t a b c| ≤ mass v * 2^28 := by
  simpa only [terms,Batch.dot_eq] using
    Batch.dot_le (le_refl (mass v)) (by decide : (0:ℤ) ≤ 2^28) h

theorem panel_lt (hi : i < Fit.count w false) (hj : j < Fit.count false w)
    (hk : k < Fit.count false w) (hm : budget g < 2^63) (a b c : Input) :
    |panel g w i j k a b c| < 2^63 := by
  have h₁ := terms_size g.a (first w i) a b c (edge_size hi a)
  have h₂ := terms_size g.b (second w j) a b c (edge_size hj b)
  have h₃ := terms_size g.c (third w k) a b c (edge_size hk c)
  have h₄ := terms_size g.d (Fit.tensor w i j k) a b c (joint_size hi hj hk a b c)
  apply lt_of_le_of_lt _ hm
  unfold panel budget
  rw [add_mul,add_mul,add_mul,← add_assoc,← add_assoc,← add_assoc]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add le_rfl h₁)) h₂)) h₃)) h₄)

theorem decode (hi : i < Fit.count w false) (hj : j < Fit.count false w)
    (hk : k < Fit.count false w) (hm : budget g < 2^63) :
    biased w g i j k < 2^(64*216) ∧
    ofWord (biased w g i j k) = panel g w i j k := by
  let f := flatten (panel g w i j k)
  have hl (n : ℕ) : |f n| < 2^63 := panel_lt hi hj hk hm _ _ _
  have ha (n : ℕ) (_ : n < 216) : 0 ≤ f n + 2^63 := by
    have := abs_lt.mp (hl n)
    omega
  have hb (n : ℕ) (_ : n < 216) : (f n + 2^63).toNat < 2^64 := by
    have := abs_lt.mp (hl n)
    omega
  rw [biased,word_eq,← seq_const,← seq_add,seq_toNat ha]
  refine ⟨packSum_lt _ _ _ hb,?_⟩
  funext a b c
  have ht : 36*a.val+6*b.val+c.val < 216 := by omega
  rw [ofWord,slot_packSum _ _ _ hb _ ht,Int.toNat_of_nonneg (ha _ ht),add_sub_cancel_right]
  obtain ⟨x,y,z⟩ := position a b c
  simp only [f,flatten,x,y,z]

end Patch

theorem packed_sound {w : Bool} {g : Weight} {i j k : ℕ}
    (hi : i < Fit.count w false) (hj : j < Fit.count false w) (hk : k < Fit.count false w)
    (h : packed w g i j k = true) : Nonneg (panel g w i j k) := by
  obtain ⟨hm,ht⟩ := Bool.and_eq_true_iff.mp h
  have h' := Patch.decode hi hj hk (g := g) (of_decide_eq_true hm)
  rw [Cut.forced] at ht
  rw [← h'.2]
  exact passes_sound h'.1 ht

end T22.Price.Chart.Tri
#print axioms T22.Price.Chart.Tri.packed_sound
