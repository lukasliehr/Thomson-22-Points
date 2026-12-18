import T22.RefStrongLoss

noncomputable section
namespace T22.Labelled.Seal.Case
open Factory T22.Labelled.Kronecker Entry MvPolynomial
open CAP.Wsos (Params sqSum nmon monoGo nth sqSum_exists spreadDot)
open scoped RealInnerProductSpace

def schedule : List (List ℕ) := [[0],
  [0,21600,17760,480],
  [0,21600,17760,480,43200,39360,35520,22080,18240,960],
  [0,21600,17760,480,43200,39360,35520,22080,18240,960,64800,60960,57120,53280,43680,39840,36000,22560,18720,1440],
  [0,21600,17760,480,43200,39360,35520,22080,18240,960,64800,60960,57120,53280,43680,39840,36000,22560,18720,1440,86400,82560,78720,74880,71040,65280,61440,57600,53760,44160,40320,36480,23040,19200,1920],
  [0],
  [0,17760,21600,480],
  [0,17760,21600,480,35520,39360,43200,18240,22080,960],
  [0,17760,21600,480,35520,39360,43200,18240,22080,960,53280,57120,60960,64800,36000,39840,43680,18720,22560,1440],
  [0,17760,21600,480,35520,39360,43200,18240,22080,960,53280,57120,60960,64800,36000,39840,43680,18720,22560,1440,71040,74880,78720,82560,86400,53760,57600,61440,65280,36480,40320,44160,19200,23040,1920],
  [0],
  [0,21600,480,17760],
  [0,21600,480,17760,43200,22080,960,39360,18240,35520],
  [0,21600,480,17760,43200,22080,960,39360,18240,35520,64800,43680,22560,1440,60960,39840,18720,57120,36000,53280],
  [0,21600,480,17760,43200,22080,960,39360,18240,35520,64800,43680,22560,1440,60960,39840,18720,57120,36000,53280,86400,65280,44160,23040,1920,82560,61440,40320,19200,78720,57600,36480,74880,53760,71040],
  [0],
  [0,480,21600,17760],
  [0,480,21600,17760,960,22080,43200,18240,39360,35520],
  [0,480,21600,17760,960,22080,43200,18240,39360,35520,1440,22560,43680,64800,18720,39840,60960,36000,57120,53280],
  [0,480,21600,17760,960,22080,43200,18240,39360,35520,1440,22560,43680,64800,18720,39840,60960,36000,57120,53280,1920,23040,44160,65280,86400,19200,40320,61440,82560,36480,57600,78720,53760,74880,71040],
  [0],
  [0,17760,480,21600],
  [0,17760,480,21600,35520,18240,960,39360,22080,43200],
  [0,17760,480,21600,35520,18240,960,39360,22080,43200,53280,36000,18720,1440,57120,39840,22560,60960,43680,64800],
  [0,17760,480,21600,35520,18240,960,39360,22080,43200,53280,36000,18720,1440,57120,39840,22560,60960,43680,64800,71040,53760,36480,19200,1920,74880,57600,40320,23040,78720,61440,44160,82560,65280,86400],
  [0],
  [0,480,17760,21600],
  [0,480,17760,21600,960,18240,35520,22080,39360,43200],
  [0,480,17760,21600,960,18240,35520,22080,39360,43200,1440,18720,36000,53280,22560,39840,57120,43680,60960,64800],
  [0,480,17760,21600,960,18240,35520,22080,39360,43200,1440,18720,36000,53280,22560,39840,57120,43680,60960,64800,1920,19200,36480,53760,71040,23040,40320,57600,74880,44160,61440,78720,65280,82560,86400]]

variable (g : Case)
def delta (b : ℕ) := min 4 (g.degree - (if b = 0 then 0 else if b = 7 then 2 else 1))

def col (code b : ℕ) : ℕ → ℕ :=
  let w := pick g.blocks (8*(code/8)+b)
  let ps := schedule.getD (5*(code%8)+g.delta b) []
  fun i => spreadDot 48 (CAP.mask 48) ps (CAP.slot (48*nmon (g.delta b)) w i) 0

def monomials (b : ℕ) : ℕ :=
  nth (monoGo 480 (480*37) (480*45) 5 1 1 1) (g.delta b)

def sq (code b : ℕ) : Entry :=
  let m := g.monomials b
  let n := nmon (g.delta b)
  let z := n * 2^47
  ⟨4^34,g.delta b + g.delta b,n * (z*z),
    sqSum (CAP.mask 48 * m) (2^47*m) (g.col code b) n⟩

theorem sq_correct (code b : ℕ) :
    ∃ F : Poly, Models triLayout (g.sq code b) F ∧ ∀ x : Vector3, 0 ≤ eval x F :=
  have hd : g.delta b ≤ 4 := min_le_left _ _
  have hδ : g.delta b ≤ triLayout.D := hd.trans (by decide)
  have ⟨G,hB,hV,hG⟩ := sqSum_exists triLayout CAP.Wsos.layoutInj_8 (by decide) (by decide)
    (by decide) (by decide) (by decide) hδ (g.col code b) (nmon (g.delta b))
  have hm : g.monomials b = CAP.Wsos.monoN triLayout (g.delta b) :=
    CAP.Wsos.nth_monos triLayout (Nat.lt_succ_of_le hd)
  have he : CAP.Wsos.ev triLayout G = (g.sq code b).num :=
    by simpa only [sq,hm] using! hV.symm
  have hs : liftZ G = C ((g.sq code b).den : ℝ) * (C (1/4^34:ℝ) * liftZ G) :=
    by rw [← mul_assoc,← C_mul]; norm_num [sq]
  ⟨C (1/4^34:ℝ) * liftZ G,⟨by norm_num [sq],G,hB,he,hs⟩,
    fun x => (by simpa only [map_mul,eval_C] using!
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4^34) (hG ((eval x).comp liftZ))))⟩

def charge (code : ℕ) (d : Entry) : Entry :=
  sumF fun b : Fin 8 => (wt triLayout d (weight code b.val)).times (g.sq code b.val)

theorem charge_correct (code : ℕ) {d : Entry} {D : Poly} (h : Models triLayout d D) :
    ∃ F : Poly, Models triLayout (g.charge code d) F ∧
      ∀ x : Vector3, Cube x → 0 ≤ eval x D → 0 ≤ eval x F :=
  have ex : ∀ b : Fin 8, ∃ G : Poly, Models triLayout (g.sq code b.val) G ∧ ∀ x : Vector3, 0 ≤ eval x G :=
    fun b => g.sq_correct code b.val
  let G := fun b => (ex b).choose
  have hh (b : Fin 8) := (ex b).choose_spec
  ⟨∑ b : Fin 8, (weight code b.val).poly D * G b,
    Models.sumF (fun b : Fin 8 => (h.wt (weight code b.val)).times (hh b).1),
    fun x hx hd => (by rw [map_sum]
                       exact Finset.sum_nonneg fun b _ =>
                         (mul_nonneg (Weight.nonneg hx hd (weight code b.val)) ((hh b).2 x)).trans_eq
                         (map_mul (eval x) _ _).symm)⟩

theorem det_eq {u v w : Entry} {U V W : Poly}
    (hu : Models triLayout u U) (hv : Models triLayout v V) (hw : Models triLayout w W) :
    Models triLayout (Kronecker.det u v w) (determinant U V W) :=
  ((((Models.one.plus (((Models.two.times hu).times hv).times hw)).minus
    (hu.power 2)).minus (hv.power 2)).minus (hw.power 2))

def lhs (i j k : Label) (u v w : Entry) : Entry :=
  let x := variableAt triLayout 0
  let y := variableAt triLayout 1
  let z := variableAt triLayout 2
  (((g.sharesAt i j k x).plus (g.sharesAt i k j y)).plus (g.sharesAt j k i z)).minus
    ((integer 2).times (((g.rooted i j k u v w x y).plus
      (g.rooted j i k u w v x z)).plus (g.rooted k i j v w u y z)))

def difference (i j k : Label) : Entry :=
  let u := Seal.product (tag g.q i j) 0
  let v := Seal.product (tag g.q i k) 1
  let w := Seal.product (tag g.q j k) 2
  (g.lhs i j k u v w).minus (g.charge (lookup g.squareIndex i j k.val) (Kronecker.det u v w))

def triTest (a : Entry) (b : ℕ) : Bool :=
  Digits.check triLayout triLayout.slots a &&
    decide (((b:ℤ)-2^127)*a.den ≤ 10^30 * Digits.score triLayout.W triLayout.slots a.num)

def pass (i j k : Label) : Bool :=
  triTest (g.difference i j k) (g.led.net i.val j.val k.val)

theorem triangle_eq (ok : validStore g.rows = true)
    {i j k : Label} (h : CAP.ThreePoint.Distinct3 i j k) :
    let u := (segment g.q i j).prod.affine 0
    let v := (segment g.q i k).prod.affine 1
    let w := (segment g.q j k).prod.affine 2
    ∃ F : Poly, Models triLayout (g.difference i j k) (g.forms.triplePoly i j k u v w - F) ∧
      ∀ x : Vector3, Cube x → 0 ≤ eval x (determinant u v w) → 0 ≤ eval x F :=
  have hu := Seal.product_eq (tag g.q i j) 0
  have hv := Seal.product_eq (tag g.q i k) 1
  have hw := Seal.product_eq (tag g.q j k) 2
  have hx := g.at_axis h.1 0
  have hy := g.at_axis h.2.1 1
  have hz := g.at_axis h.2.2 2
  have hs := ((g.sharesAt_eq k hx).plus (g.sharesAt_eq j hy)).plus (g.sharesAt_eq i hz)
  have hr := ((g.rooted_eq ok hu hv hw hx hy).plus
     (g.rooted_eq ok hu hw hv (g.swap hx) hz)).plus
       (g.rooted_eq ok hv hw hu (g.swap hy) (g.swap hz))
  have ⟨F,hF,hpos⟩ := g.charge_correct (lookup g.squareIndex i j k.val) (det_eq hu hv hw)
  ⟨F,(hs.minus (Models.two.times hr)).minus hF,hpos⟩

end T22.Labelled.Seal.Case
