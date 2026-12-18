import T22.RankMarkedJoint

/-! Variable-column weighted Gram certificates. In this version
the unused minorIndex word holds the number of 64-bit columns
per block. No rank or alignment hypothesis is needed on those
columns. A face retains its original supplementary determinant. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open Factory T22.Labelled.Kronecker Entry MvPolynomial
open CAP.Wsos (Params sqSum nmon monoGo nth sqSum_exists spreadDot)
open scoped RealInnerProductSpace
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

variable (g : Marked)

def rankAt (code b : ℕ) := CAP.slot 8 g.minorIndex (8*(code/8)+b)

def thin_col (code b : ℕ) : ℕ → ℕ :=
  let w := pick g.blocks (8*(code/8)+b)
  let ps := g.c_schedule.getD (6*(code%8)+g.c_delta b) []
  fun i => spreadDot 64 (CAP.mask 64) ps (CAP.slot (64*nmon (g.c_delta b)) w i) 0

def thin_sq (code b : ℕ) : Entry :=
  let m := g.c_monomials b
  let n := nmon (g.c_delta b)
  let z := n * 2^63
  ⟨4^58,g.c_delta b + g.c_delta b,g.rankAt code b * (z*z),
    sqSum (CAP.mask 64 * m) (2^63*m) (g.thin_col code b) (g.rankAt code b)⟩

theorem thin_sq_correct (code b : ℕ) :
    ∃ F : Poly, Models g.slim (g.thin_sq code b) F ∧ ∀ x : Vector3, 0 ≤ eval x F :=
  have hd : g.c_delta b ≤ g.slim.d := min_le_left _ _
  have hδ : g.c_delta b ≤ g.slim.D := hd.trans (by unfold slim layout; split_ifs <;> decide)
  let P : Params := { g.slim with w0 := 64 }
  have hw : P.w0 = 64 := rfl
  have hlo : 1 ≤ P.w0 := by rw [hw]; decide
  have hhi : P.w0 ≤ P.W := by
    change 64 ≤ g.slim.W
    unfold slim layout
    split_ifs <;> decide
  have hk := g.slim_sound
  have ⟨G,hB,hV,hG⟩ := sqSum_exists P hk.layout hk.first hk.second hk.size
    hlo hhi hδ (g.thin_col code b) (g.rankAt code b)
  have hm : g.c_monomials b = CAP.Wsos.monoN P (g.c_delta b) :=
    CAP.Wsos.nth_monos P (Nat.lt_succ_of_le hd)
  have he : CAP.Wsos.ev g.slim G = (g.thin_sq code b).num :=
    by simpa only [thin_sq,hm,hw] using! hV.symm
  have hs : liftZ G = C ((g.thin_sq code b).den : ℝ) * (C (1/4^58:ℝ) * liftZ G) :=
    by rw [← mul_assoc,← C_mul]; norm_num [thin_sq]
  ⟨C (1/4^58:ℝ) * liftZ G,⟨by norm_num [thin_sq],G,by simpa only [hw] using! hB,he,hs⟩,
    fun x => (by simpa only [map_mul,eval_C] using!
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4^58) (hG ((eval x).comp liftZ))))⟩

def thin_charge (code : ℕ) (d : Entry) : Entry :=
  sumF fun b : Fin 8 => (wt g.slim d (weight code b.val)).times (g.thin_sq code b.val)

theorem thin_charge_correct (code : ℕ) {d : Entry} {D : Poly} (h : Models g.slim d D) :
    ∃ F : Poly, Models g.slim (g.thin_charge code d) F ∧
      ∀ x : Vector3, Cube x → 0 ≤ eval x D → 0 ≤ eval x F :=
  have ex : ∀ b : Fin 8, ∃ G : Poly, Models g.slim (g.thin_sq code b.val) G ∧ ∀ x : Vector3, 0 ≤ eval x G :=
    fun b => g.thin_sq_correct code b.val
  let G := fun b => (ex b).choose
  have hh (b : Fin 8) := (ex b).choose_spec
  ⟨∑ b : Fin 8, (weight code b.val).poly D * G b,
    Models.sumF (fun b : Fin 8 => (h.wt (weight code b.val)).times (hh b).1),
    fun x hx hd => (by rw [map_sum]
                       exact Finset.sum_nonneg fun b _ =>
                         (mul_nonneg (Weight.nonneg hx hd (weight code b.val)) ((hh b).2 x)).trans_eq
                         (map_mul (eval x) _ _).symm)⟩

def thin_debit (code : ℕ) (d : Entry) : Entry :=
  if code = 65535 then integer 0 else g.thin_charge code d

theorem thin_debit_correct (code : ℕ) {d : Entry} {D : Poly} (h : Models g.slim d D) :
    ∃ F : Poly, Models g.slim (g.thin_debit code d) F ∧
      ∀ x : Vector3, Cube x → 0 ≤ eval x D → 0 ≤ eval x F :=
  if he : code = 65535 then by
    rw [thin_debit,if_pos he]; exact ⟨0,Models.zero,fun _ _ _ => by simp⟩
  else by rw [thin_debit,if_neg he]; exact g.thin_charge_correct code h

def thinDiff (i j k : Label) : Entry :=
  let u := product g.slim g.word i j 0
  let v := product g.slim g.word i k 1
  let w := product g.slim g.word j k 2
  (g.directLhs i j k u v w).minus
    (g.thin_debit (lookup g.squareIndex i j k.val) (Kronecker.det u v w))

theorem thin_eq (hb : g.empty = true) (ok : validStore g.rows = true)
    {i j k : Label} (h : CAP.ThreePoint.Distinct3 i j k) :
    let u := (segment g.word i j).affine 0
    let v := (segment g.word i k).affine 1
    let w := (segment g.word j k).affine 2
    ∃ F : Poly, Models g.slim (g.thinDiff i j k) (g.forms.triplePoly i j k u v w - F) ∧
      ∀ x : Vector3, Cube x → 0 ≤ eval x (determinant u v w) → 0 ≤ eval x F :=
  have hu := product_eq g.slim g.word i j 0
  have hv := product_eq g.slim g.word i k 1
  have hw := product_eq g.slim g.word j k 2
  have hx := g.at_axis g.slim h.1 0
  have hy := g.at_axis g.slim h.2.1 1
  have hz := g.at_axis g.slim h.2.2 2
  have hs := ((g.sharesAt_eq k hx).plus (g.sharesAt_eq j hy)).plus (g.sharesAt_eq i hz)
  have axis {a b : Label} (e : a ≠ b) (t : Fin 3) :
      plug (norm g.word a b) ((segment g.word a b).affine t) = X t := by
    rw [norm,if_neg e,norm_affine]
  have rev {a b : Label} (e : a ≠ b) (t : Fin 3) :
      plug (norm g.word b a) ((segment g.word a b).affine t) = X t := by
    rw [norm,if_neg e.symm,segment_swap g.word b a,norm_affine]
  have hr := ((g.collectRoot_eq hb ok hu hv hw (axis h.1 0) (axis h.2.1 1)).plus
     (g.collectRoot_eq hb ok hu hw hv (rev h.1 0) (axis h.2.2 2))).plus
       (g.collectRoot_eq hb ok hv hw hu (rev h.2.1 1) (rev h.2.2 2))
  have ⟨F,hF,hpos⟩ := g.thin_debit_correct (lookup g.squareIndex i j k.val) (g.c_det_eq hu hv hw)
  ⟨F,(hs.minus (Models.two.times hr)).minus hF,hpos⟩

end T22.Labelled.Seal.Marked
