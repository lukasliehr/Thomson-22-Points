import T22.RefRoot

noncomputable section
namespace T22.Labelled.Kronecker
open MvPolynomial Factory Entry

def triLeft (i j k : Label) (u v w : Entry) : Entry :=
  let x := variableAt triples 0
  let y := variableAt triples 1
  let z := variableAt triples 2
  (((sharesAt i j k x).plus (sharesAt i k j y)).plus (sharesAt j k i z)).minus
    ((integer 2).times (((root i j k u v w x y).plus
      (root j i k u w v x z)).plus (root k i j v w u y z)))

def det (u v w : Entry) : Entry :=
  ((((integer 1).plus ((((integer 2).times u).times v).times w)).minus
    (u.power 2)).minus (v.power 2)).minus (w.power 2)

def tripleDifference (i j k : Label) : Entry :=
  let u := product (band i j) 0
  let v := product (band i k) 1
  let w := product (band j k) 2
  (triLeft i j k u v w).minus (tripleRight i j k (det u v w))

theorem det_eq {u v w : Entry} {U V W : Poly}
    (hu : Models triples u U) (hv : Models triples v V) (hw : Models triples w W) :
    Models triples (det u v w) (determinant U V W) :=
  ((((Models.one.plus (((Models.two.times hu).times hv).times hw)).minus
    (hu.power 2)).minus (hv.power 2)).minus (hw.power 2))

def triplePass (i j k : Label) : Bool := (tripleDifference i j k).verify triples

theorem triple_sound {i j k : Label} (h : CAP.ThreePoint.Distinct3 i j k)
    (ok : triplePass i j k = true) : (sheet (forms candidate)).TripleCheck i j k :=
  have hu := product_eq (band i j) 0
  have hv := product_eq (band i k) 1
  have hw := product_eq (band j k) 2
  have hx := coord_x i j 0
  have hy := coord_x i k 1
  have hz := coord_x j k 2
  have hs := ((sharesAt_eq k h.1 hx).plus (sharesAt_eq j h.2.1 hy)).plus
      (sharesAt_eq i h.2.2 hz)
  have hr := ((root_eq hu hv hw hx hy).plus
     (root_eq hu hw hv (coord_swap hx) hz)).plus
       (root_eq hv hw hu (coord_swap hy) (coord_swap hz))
  have hd := (hs.minus (Models.two.times hr)).minus
    (tripleRight_correct i j k (det_eq hu hv hw))
  sub_eq_zero.mp (hd.verify triples_sound ok)

end T22.Labelled.Kronecker
