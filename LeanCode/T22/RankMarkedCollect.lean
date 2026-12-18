import T22.RankMarkedDot

/-! Group each root's homogeneous coefficients by angular order.
Use direct signed sums at the Kronecker point and a single common
denominator per order. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open CAP.Wsos (Params)
set_option maxHeartbeats 3500000

variable (g : Marked)

def collect (i j h : Label) (k : ℕ) (a b : Fin 3) : Entry :=
  Packed.term g.slim a b (g.y i j k) (g.y i h k)
    (g.count i j k) (g.count i h k)

theorem collect_eq (ok : validStore g.rows = true) {i j h : Label}
    (k : ℕ) {a b : Fin 3} {U V : Poly}
    (hx : plug (norm g.word i j) U = X a)
    (hy : plug (norm g.word i h) V = X b) :
    Models g.slim (g.collect i j h k a b)
      (∑ r : Fin 106, plug (g.feat i j k r) U * plug (g.feat i h k r) V) :=
  let u := plug (norm g.word i j) U
  let v := plug (norm g.word i h) V
  let A := fun r : Fin 106 => fun d => C ((entry (g.y i j k d) r.val : ℝ)/2^39)*u^d
  let B := fun r : Fin 106 => fun e => C ((entry (g.y i h k e) r.val : ℝ)/2^39)*v^e
  have hp := Packed.term_model g.slim a b (g.y i j k) (g.y i h k)
    (g.count i j k) (g.count i h k) (fun _ => load_ok ok _) (fun _ => load_ok ok _)
  have he (d e : ℕ) : C ((Fast.dot (g.y i j k d) (g.y i h k e) : ℝ) / 4^39) *
      X a ^ d * X b ^ e = ∑ r : Fin 106, A r d * B r e := by
    rw [← hx,← hy]
    exact (g.gram_eq ok i j h k d e (u^d) (v^e)).symm
  hp.congr ((sum_congr rfl fun d _ => sum_congr rfl fun e _ => he d e).trans
    ((product_sum _ _ A B).symm.trans (sum_congr rfl fun r _ => congrArg₂ (· * ·)
      (g.feature_poly i j k r U).symm (g.feature_poly i h k r V).symm)))

def collectRoot (i j h : Label) (u v w : Entry) (a b : Fin 3) : Entry :=
  if g.nilRoot i j h then integer 0
  else total (fun k => (g.collect i j h k a b).times (arc u v w k)) g.orders

theorem collectRoot_eq (hb : g.empty = true) (ok : validStore g.rows = true)
    {i j h : Label} {u v w : Entry} {a b : Fin 3} {U V W : Poly}
    (hu : Models g.slim u U) (hv : Models g.slim v V) (hw : Models g.slim w W)
    (hx : plug (norm g.word i j) U = X a)
    (hy : plug (norm g.word i h) V = X b) :
    Models g.slim (g.collectRoot i j h u v w a b) (g.forms.rootPoly i j h U V W) := by
  unfold collectRoot
  split
  case isTrue he =>
    apply Models.zero.congr
    symm
    simp only [Data.rootPoly,forms,root]
    apply sum_eq_zero
    intro p _
    rcases Bool.or_eq_true_iff.mp (g.nilRoot_ok he) with f|f
    · simp [feat_zero hb f p,plug]
    · simp [feat_zero hb f p,plug]
  case isFalse =>
    let t := fun k => (∑ r : Fin 106, plug (g.feat i j k r) U *
        plug (g.feat i h k r) V) * circle U V W k
    exact (Models.total (q := t) g.orders fun k _ =>
        (g.collect_eq ok k hx hy).times (arc_eq hu hv hw k)).congr
      ((Fin.sum_univ_eq_sum_range t g.orders).symm.trans
        (by unfold Data.rootPoly forms root
            simp [Matrix.one_apply,t]))

def directLhs (i j k : Label) (u v w : Entry) : Entry :=
  let x := variableAt g.slim 0
  let y := variableAt g.slim 1
  let z := variableAt g.slim 2
  (((g.sharesAt i j k x).plus (g.sharesAt i k j y)).plus (g.sharesAt j k i z)).minus
    ((integer 2).times (((g.collectRoot i j k u v w 0 1).plus
      (g.collectRoot j i k u w v 0 2)).plus (g.collectRoot k i j v w u 1 2)))

def directDiff (i j k : Label) : Entry :=
  let u := product g.slim g.word i j 0
  let v := product g.slim g.word i k 1
  let w := product g.slim g.word j k 2
  (g.directLhs i j k u v w).minus
    (g.c_debit (lookup g.squareIndex i j k.val) (Kronecker.det u v w))

theorem direct_eq (hb : g.empty = true) (ok : validStore g.rows = true)
    {i j k : Label} (h : CAP.ThreePoint.Distinct3 i j k) :
    let u := (segment g.word i j).affine 0
    let v := (segment g.word i k).affine 1
    let w := (segment g.word j k).affine 2
    ∃ F : Poly, Models g.slim (g.directDiff i j k) (g.forms.triplePoly i j k u v w - F) ∧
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
  have ⟨F,hF,hpos⟩ := g.c_debit_correct (lookup g.squareIndex i j k.val) (g.c_det_eq hu hv hw)
  ⟨F,(hs.minus (Models.two.times hr)).minus hF,hpos⟩

end T22.Labelled.Seal.Marked
