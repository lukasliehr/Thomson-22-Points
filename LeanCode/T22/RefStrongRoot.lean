import T22.RefStrongModel

noncomputable section
namespace T22.Labelled.Seal.Case
open Factory T22.Labelled.Kronecker MvPolynomial Finset Entry
open CAP.Wsos (Params)

theorem product_sum {A : Type} [CommRing A] (n m : ℕ)
    (a b : Fin 106 → ℕ → A) :
    (∑ r, (∑ d ∈ range n, a r d) * (∑ e ∈ range m, b r e)) =
      ∑ d ∈ range n, ∑ e ∈ range m, ∑ r, a r d * b r e :=
  calc
    _ = ∑ r, ∑ d ∈ range n, ∑ e ∈ range m, a r d * b r e :=
      by simp only [sum_mul]; simp only [mul_sum]
    _ = ∑ d ∈ range n, ∑ r, ∑ e ∈ range m, a r d * b r e := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

variable (g : Case)

theorem feature_poly (i j : Label) (k : ℕ) (a : Fin 106) (U : Poly) :
    plug (g.feat i j k a) U =
    ∑ d ∈ range (g.count i j k),
      C ((entry (g.y i j k d) a.val : ℝ)/2^34) * (plug (norm g.q i j) U)^d :=
  by simp only [feat,plug,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,
       Polynomial.eval₂_C,Polynomial.eval₂_pow]

theorem gram_eq (ok : validStore g.rows = true) (i j h : Label) (k d e : ℕ) (u v : Poly) :
    (∑ r : Fin 106, (C ((entry (g.y i j k d) r.val : ℝ)/2^34)*u) *
      (C ((entry (g.y i h k e) r.val : ℝ)/2^34)*v)) =
      C ((g.gramTerm i j h k d e : ℝ)/4^34)*u*v :=
  have a : Row.Facts (g.y i j k d) := load_ok ok _
  have b : Row.Facts (g.y i h k e) := load_ok ok _
  by rw [gramTerm, Row.dot_correct a b]
     exact Fast.sum_product _ _ u v

theorem bilinear_eq (ok : validStore g.rows = true) {P : Params} {i j h : Label}
    (k : ℕ) {x v : Entry} {U V : Poly} (hx : g.Good P i j x U) (hv : g.Good P i h v V) :
    Models P (g.bilinear i j h k x v)
      (∑ r : Fin 106, plug (g.feat i j k r) U * plug (g.feat i h k r) V) :=
  let u := plug (norm g.q i j) U
  let w := plug (norm g.q i h) V
  let A := fun r : Fin 106 => fun d => C ((entry (g.y i j k d) r.val : ℝ)/2^34)*u^d
  let B := fun r : Fin 106 => fun e => C ((entry (g.y i h k e) r.val : ℝ)/2^34)*w^e
  let T := fun d e => ∑ r : Fin 106, A r d * B r e
  let n := g.count i j k
  let m := g.count i h k
  have hp : Models P (g.bilinear i j h k x v) (∑ d ∈ range n, ∑ e ∈ range m, T d e) :=
    Models.total (q := fun d => ∑ e ∈ range m, T d e) n fun d _ =>
      Models.total (q := T d) m fun e _ =>
        ((((Models.rat (g.gramTerm i j h k d e) (4^34) (by norm_num)).times
          (Models.power hx d)).times (Models.power hv e)).congr
            ((show C ((g.gramTerm i j h k d e : ℝ) / (↑(4^34 : ℕ) : ℝ)) * u^d * w^e =
               C ((g.gramTerm i j h k d e : ℝ) / 4^34) * u^d * w^e by simp only [Nat.cast_pow,Nat.cast_ofNat]).trans
              (g.gram_eq ok i j h k d e (u^d) (w^e)).symm))
  hp.congr ((product_sum n m A B).symm.trans
    (sum_congr rfl fun a _ => congrArg₂ (· * ·)
      (g.feature_poly i j k a U).symm (g.feature_poly i h k a V).symm))

theorem rooted_eq (ok : validStore g.rows = true) {P : Params} {i j h : Label}
    {u v w x y : Entry} {U V W : Poly} (hu : Models P u U) (hv : Models P v V) (hw : Models P w W)
    (hx : g.Good P i j x U) (hy : g.Good P i h y V) :
    Models P (g.rooted i j h u v w x y) (g.forms.rootPoly i j h U V W) :=
  let t := fun k => (∑ r : Fin 106, plug (g.feat i j k r) U *
      plug (g.feat i h k r) V) * circle U V W k
  (Models.total (q := t) g.orders fun k _ =>
      (g.bilinear_eq ok k hx hy).times (arc_eq hu hv hw k)).congr
    ((Fin.sum_univ_eq_sum_range t g.orders).symm.trans
      (by unfold Data.rootPoly forms root
          simp [Matrix.one_apply,t]))

def zNum (l : ℕ) (i j : Label) : ℤ := Fast.dot (g.z l i) (g.z l j)

theorem z_eq (ok : validStore g.rows = true) (l : ℕ) (i j : Label) :
    gram (g.zMat l) 42 i j = (g.zNum l i j : ℝ)/4^42 :=
  have a : Row.Facts (g.z l i) := load_ok ok _
  have b : Row.Facts (g.z l j) := load_ok ok _
  by rw [zNum,Row.dot_correct a b,gram_entry,← Fin.sum_univ_eq_sum_range
      (fun a => entry (g.z l i) a * entry (g.z l j) a) 106]
     simp only [zMat,Int.cast_sum,Int.cast_mul]

end T22.Labelled.Seal.Case
