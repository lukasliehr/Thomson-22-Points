import T22.RefBilinear
import T22.RefMasked

noncomputable section
namespace T22.Labelled.Fast
open Factory T22.Labelled.Kronecker Entry MvPolynomial
open scoped RealInnerProductSpace

def charge (code : ℕ) (d : Entry) : Entry :=
  sumF fun b : Fin 8 => (wt triples d (weight code b.val)).times (sq code b.val)

theorem charge_correct (code : ℕ) {d : Entry} {D : Poly} (h : Models triples d D) :
    ∃ F : Poly, Models triples (charge code d) F ∧
      ∀ x : Vector3, Cube x → 0 ≤ eval x D → 0 ≤ eval x F :=
  have ex : ∀ b : Fin 8, ∃ G : Poly, Models triples (sq code b.val) G ∧ ∀ x : Vector3, 0 ≤ eval x G :=
    fun b => sq_correct code b.val
  let G := fun b => (ex b).choose
  have hh (b : Fin 8) := (ex b).choose_spec
  ⟨∑ b : Fin 8, (weight code b.val).poly D * G b,
    Models.sumF (fun b : Fin 8 => (h.wt (weight code b.val)).times (hh b).1),
    fun x hx hd => (by rw [map_sum]
                       exact Finset.sum_nonneg fun b _ => ((mul_nonneg (Weight.nonneg hx hd (weight code b.val)) ((hh b).2 x)).trans_eq (map_mul (eval x) _ _).symm))⟩

def lhs (i j k : Label) (u v w : Entry) : Entry :=
  let x := variableAt triples 0
  let y := variableAt triples 1
  let z := variableAt triples 2
  (((sharesAt i j k x).plus (sharesAt i k j y)).plus (sharesAt j k i z)).minus
    ((integer 2).times (((packedRoot i j k u v w x y).plus
      (packedRoot j i k u w v x z)).plus (packedRoot k i j v w u y z)))

def rhs (i j k : Label) (d : Entry) : Entry :=
  (Kronecker.tail triples (Residual.tripleRow i j k) (Residual.tPowers i j k)).plus
    (charge (lookup squareLink i j k.val) d)

def difference (i j k : Label) : Entry :=
  let u := product (band i j) 0
  let v := product (band i k) 1
  let w := product (band j k) 2
  (lhs i j k u v w).minus (rhs i j k (det u v w))

def pass (i j k : Label) : Bool := (difference i j k).verify triples

open Unordered in
theorem polynomial {i j k : Label} (h : CAP.ThreePoint.Distinct3 i j k)
    (ok : pass i j k = true) :
    let u := (S.I i j).affine 0
    let v := (S.I i k).affine 1
    let w := (S.I j k).affine 2
    ∀ x : Vector3, Cube x → 0 ≤ eval x (determinant u v w) →
      S.c i j k ≤ eval x (S.data.triplePoly i j k u v w) :=
  have hu := product_eq (band i j) 0
  have hv := product_eq (band i k) 1
  have hw := product_eq (band j k) 2
  have hx := coord_x i j 0
  have hy := coord_x i k 1
  have hz := coord_x j k 2
  have hs := ((sharesAt_eq k h.1 hx).plus (sharesAt_eq j h.2.1 hy)).plus
      (sharesAt_eq i h.2.2 hz)
  have hr := ((packedRoot_eq h.1 h.2.1 hu hv hw hx hy).plus
     (packedRoot_eq h.1.symm h.2.2 hu hw hv (coord_swap hx) hz)).plus
       (packedRoot_eq h.2.1.symm h.2.2.symm hv hw hu (coord_swap hy) (coord_swap hz))
  have ⟨_F,hF,hpos⟩ := charge_correct (lookup squareLink i j k.val) (det_eq hu hv hw)
  have hd := (hs.minus (Models.two.times hr)).minus
    ((models_triple_tail i j k).plus hF)
  have he := sub_eq_zero.mp (hd.verify triples_sound ok)
  fun x hX hdet =>
    have le := (S.triple i j k).tail.bound hX
    le.trans ((le_add_of_nonneg_right (hpos x hX hdet)).trans_eq
      ((map_add (eval x) _ _).symm.trans (congrArg (eval x) he.symm)))

end T22.Labelled.Fast
