import T22.ForcePlainCode
import T22.ForceCrossOrder
import T22.ForceCrossLocal

/-! Symmetry and outward error accounting. Each of the three inverse-cube
errors affects exactly two ordered terms in an unordered triple. -/
namespace T22.ForcePlain
noncomputable section
open Two Finset CAP.Wsos ForceBern

def norm (w : Witness) :=
  ∑ i : Fin 15, |((w.force.getD i.val 0:ℤ):ℝ) / 2^52|

def correction (w : Witness) (i : Index) (x y z : ℝ) :=
  multiplier w x * (poly (inv i) (coord i y) * (z-x*y)) +
    norm w * ((err i:ℝ)/2^56)

def work (w : Witness) (i j : Index) (x y z : ℝ) :=
  2 * root w x y z + correction w j x y z + correction w i y x z

def plain (w : Witness) (i j k : Index) (x y z : ℝ) :=
  poly (rad w i) (coord i x) + poly (rad w j) (coord j y) + poly (rad w k) (coord k z) -
  (work w i j x y z + work w j k y z x + work w k i z x y) -
  (bound w + τ w + 22 * mass w / 1540)

def Valid (w : Witness) (i j k : Index) : Prop :=
  ∀ x y z, Allowed i x → Allowed j y → Allowed k z → 0 ≤ det x y z → 0 ≤ plain w i j k x y z

theorem root_swap (w : Witness) (hw : w ∈ witnesses) (x y z : ℝ) :
    root w x y z = root w y x z :=
  have hlen : w.blocks.length = 16 := by
    simpa [dimensions] using congrArg List.length (specification hw).2.2.1
  have hm (k : Mode) : block w k ∈ w.blocks :=
    by rw [block,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show k.val < w.blocks.length by rw [hlen]; exact k.isLt)]
       exact List.getElem_mem _
  have hp (k : Mode) (u v : Vec (block w k)) :
      pairing (block w k) u v = pairing (block w k) v u :=
    have e (i j) : (block w k).matrix i j = (block w k).matrix j i :=
      by simpa using (positive hw (hm k)).isHermitian.apply j i
    by
      simp only [pairing,dotProduct,Matrix.mulVec,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [e j i]; ring
  sum_congr rfl fun k _ =>
    congrArg₂ (· * ·) (ForceCross.qswap x y z k.val) (hp k _ _)

theorem work_swap (w : Witness) (hw : w ∈ witnesses) (i j : Index) (x y z : ℝ) :
    work w i j x y z = work w j i y x z := by rw [work,work,root_swap w hw x]; ring

theorem swap12 {w : Witness} (hw : w ∈ witnesses) {i j k : Index} (h : Valid w j i k) :
    Valid w i j k :=
  fun x y z a b c d => (h _ _ _ b a c (d.trans_eq (ForceCross.det_swap _ _ _))).trans_eq (by
    simp only [plain, work_swap w hw j i y x z, work_swap w hw i k x z y,
      work_swap w hw k j z y x]; ring)

theorem swap23 {w : Witness} (hw : w ∈ witnesses) {i j k : Index} (h : Valid w i k j) :
    Valid w i j k :=
  fun x y z a b c d => (h _ _ _ a c b (d.trans_eq (show det x y z = det x z y by unfold det; ring))).trans_eq (by
    simp only [plain, work_swap w hw j i y x z, work_swap w hw i k x z y,
      work_swap w hw k j z y x]; ring)

theorem mult_bound (w : Witness) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 0.795) :
    |multiplier w x| ≤ norm w :=
  have h : |Two.arg x| ≤ 1 :=
    abs_le.mpr ⟨by unfold Two.arg; linarith only [hx.1],by unfold Two.arg; linarith only [hx.2]⟩
  (abs_sum_le_sum_abs (fun i : Fin 15 =>
    ((w.force.getD i.val 0:ℤ):ℝ) / 2^52 * tV (Two.arg x) i.val) univ).trans
    (sum_le_sum fun i _ => (abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (abs_tV_le h _)))

theorem gram_abs {x y z : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 0.795) (hd : 0 ≤ det x y z) :
    |z-x*y| ≤ 1 :=
  have hu : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  le_of_sq_le_sq (by
    rw [sq_abs]
    unfold det at hd
    linarith only [hd,sq_nonneg x,mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg y)]) zero_le_one

def Rates (w : Witness) := ∀ (i : Index) (x : ℝ), Allowed i x →
  poly (rad w i) (coord i x) ≤ pair w x / 20 ∧
    |poly (inv i) (coord i x) - Two.f x ^ 3| ≤ (err i : ℝ)/2^56

theorem upper {w : Witness} (hw : Rates w) {i j : Index} {x y z : ℝ}
    (hx : Allowed i x) (hy : Allowed j y) (hd : 0 ≤ det x y z) :
    term w x y z ≤ root w x y z + correction w j x y z :=
  have he := (hw j y hy).2
  have h := ForceCross.scalar_product (gram_abs (subset hx) hd) (mult_bound w (subset hx))
    ((abs_sub_comm _ _).trans_le he)
  by unfold term correction; linarith only [h]

theorem work_upper {w : Witness} (hw : w ∈ witnesses) (hr : Rates w)
    {i j : Index} {x y z : ℝ} (hx : Allowed i x) (hy : Allowed j y) (hd : 0 ≤ det x y z) :
    term w x y z + term w y x z ≤ work w i j x y z :=
  have h := upper hr hy hx (hd.trans_eq (ForceCross.det_swap _ _ _))
  by rw [root_swap w hw y x z] at h; unfold work; linarith only [h, upper hr hx hy hd]

theorem transfer {w : Witness} (hw : w ∈ witnesses) (hr : Rates w)
    {i j k : Index} (h : Valid w i j k) {x y z : ℝ} (a : Allowed i x) (b : Allowed j y)
    (c : Allowed k z) (d : 0 ≤ det x y z) : 0 ≤ slack w x y z :=
  have hxy := work_upper hw hr a b d
  have hyz := work_upper hw hr b c (d.trans_eq (ForceCross.det_rotate _ _ _))
  have hzx := work_upper hw hr c a (d.trans_eq (ForceCross.det_rotate _ _ _).symm)
  have hs := h _ _ _ a b c d
  by
    unfold slack
    unfold plain at hs
    linarith only [hxy,hyz,hzx,hs,(hr i x a).1,(hr j y b).1,(hr k z c).1]

end
end T22.ForcePlain
