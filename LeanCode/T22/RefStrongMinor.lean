import T22.RefStrongPatch
import T22.MomentAngleFit

noncomputable section
namespace T22.Labelled.Seal
open Moment.Theta Real Finset MvPolynomial
open scoped RealInnerProductSpace

theorem common_support (h : Strong.Model.Accurate) (b : Bool) (w : ℕ) :
    Patch.sound ⟨b,w,if b then table1 else table0⟩ := Symbolic.signed h b

namespace Patch

theorem minorant (a b c : Fin 3) (x : Vector3) {u v w : ℝ}
    (hx : x a = Moment.Theta.north u) (hy : x b = Moment.Theta.north v)
    (hz : x c = Moment.Theta.north w)
    (hu : u ∈ Set.Icc (0.475:ℝ) 0.795) (hv : v ∈ Set.Icc (0.475:ℝ) 0.795)
    (hw : w ∈ Set.Icc (0.475:ℝ) 0.795) (d : ℕ) (l : List Patch)
    (hl : ∀ t ∈ l, t.sound) :
    eval x (polynomials a b c d l) ≤
      (l.map fun t => t.weight / (2:ℝ)^64 * sign t.p).sum * (Strong.angle u v w - 2 * π / d) := by
  induction l with
  | nil => simp [polynomials]
  | cons t l ih =>
    have e := hl t (by simp) u v w hu hv hw
    have hd : 0 ≤ (2:ℝ)/d := by positivity
    have ht : value t.terms (Moment.Theta.north u) (Moment.Theta.north v) (Moment.Theta.north w)
        - 2 * cap t.p / d ≤ sign t.p * (Strong.angle u v w - 2 * π / d) :=
      by rw [mul_sub]
         exact sub_le_sub e (by simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
           mul_le_mul_of_nonneg_left (cap_le t.p) hd)
    have h₀ : eval x (poly a b c d t) ≤
        (t.weight / (2:ℝ)^64 * sign t.p) * (Strong.angle u v w - 2 * π / d) :=
      by simpa only [poly,map_mul,map_sub,eval_C,evalList,hx,hy,hz,mul_assoc] using
           mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ t.weight / (2:ℝ)^64)
    simpa only [polynomials,List.map_cons,List.sum_cons,map_add,add_mul] using
      add_le_add h₀ (ih fun z h => hl z (List.mem_cons_of_mem _ h))

end Patch

theorem normalized_contact {Y : Config} {q : ℕ} (hs : Census.State Y q) (hf : Census.Full Y q)
    {i j : Label} (he : Rank.Labels.edge q i j = true) :
    (segment q i j).prod.coord ⟪Y i,Y j⟫ = Moment.Theta.north ⟪Y i,Y j⟫ ∧
    ⟪Y i,Y j⟫ ∈ Set.Icc (0.475:ℝ) 0.795 :=
  have e : tag q i j = 0 := by simp [tag,Packed.Bern.tag,he]
  ⟨by rw [segment,e]
      change (2*⟪Y i,Y j⟫-19/40-159/200)/(159/200-19/40) = _
      unfold Moment.Theta.north
      norm_num
      ring,
    hf i j he,hs.cap i j (Price.different he)⟩

end T22.Labelled.Seal
