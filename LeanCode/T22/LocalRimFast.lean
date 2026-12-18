import T22.LocalRimCache
import T22.LocalRimDot

/-! A faster implementation of the existing signed face expression.
Each cache hit and each sparse Gram evaluation models the original
polynomial. The accounting theorem applies without any changes. -/
noncomputable section
set_option maxRecDepth 1500
set_option Elab.async false
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker
open CAP.Wsos (Params)

namespace Rapid

structure Point where
  x : Code
  t : ℕ
  a : Fin 3

def pt (w : ℕ) (i j : Label) (a : Fin 3) : Point := ⟨Code.point w i j a,tag w i j,a⟩

def key (P : Params) (n : ℕ) (x y z : Point) : ℕ :=
  ((((((P.D*6+n)*3+x.a.val)*3+y.a.val)*3+z.a.val)*64+x.t)*64+y.t)*64+z.t

def queryAt (n : ℕ) (x y z : Point) : Code :=
  cached (fun P => table (key P n x y z)) n x.x y.x z.x

theorem query_poly (n : ℕ) (x y z : Point) :
    (queryAt n x y z).poly = (angle n x.x y.x z.x).poly := rfl

theorem q_cont (p : Bool) (x y z : Point) :
    (queryAt p.toNat x y z).poly = (Code.contact p x.x y.x z.x).poly := by
  rw [query_poly]; cases p <;> rfl

theorem q_opp (p : Bool) (x y z : Point) :
    (queryAt (2+p.toNat) x y z).poly = (Code.opposite p x.x y.x z.x).poly := by
  rw [query_poly]; cases p <;> rfl

theorem q_inc (p : Bool) (x y z : Point) :
    (queryAt (4+p.toNat) x y z).poly = (Code.incident p x.x y.x z.x).poly := by
  rw [query_poly]; cases p <;> rfl

theorem q_inc0 (x y z : Point) :
    (queryAt 4 x y z).poly = (Code.incident false x.x y.x z.x).poly :=
  q_inc false _ _ _

theorem avg_eq (m : ℕ) {a b c d : Code} (h : a.poly = c.poly) (k : b.poly = d.poly) :
    (Code.average m a b).poly = (Code.average m c d).poly := by
  have hm (a b : Code) : (a*b).poly = a.poly*b.poly := rfl
  have ha (a b : Code) : (a+b).poly = a.poly+b.poly := rfl
  unfold Code.average
  split_ifs <;> simp only [ha,hm,h,k]

def fee (p : Bool) (m : ℕ) (s : Spot) (x y z : Point) : Code :=
  match s with
  | .full => Code.average m (queryAt p.toNat x y z) (queryAt p.toNat x z y)
  | .weak => Code.average m (queryAt (2+p.toNat) x y z) (queryAt (2+p.toNat) x z y)
  | .left => queryAt (4+p.toNat) y x z
  | .right => queryAt (4+p.toNat) z x y

theorem fee_eq (p : Bool) (m : ℕ) (s : Spot) (x y z : Point) :
    (fee p m s x y z).poly = (Code.angle p m s x.x y.x z.x).poly := by
  cases s
  · exact avg_eq m (q_cont p x y z) (q_cont p x z y)
  · exact avg_eq m (q_opp p x y z) (q_opp p x z y)
  · exact q_inc p y x z
  · exact q_inc p z x y

theorem mul_eq (a b : Code) : (a*b).poly = a.poly*b.poly := rfl
theorem sub_eq (a b : Code) : (a-b).poly = a.poly-b.poly := rfl
theorem add_eq (a b : Code) : (a+b).poly = a.poly+b.poly := rfl

def weak (B : Border) (m : ℕ) (x y z : Point) : Code :=
  let r := Code.inserted x.x
  let price := Code.weight B.slope + Code.pos B.inner r + Code.weight B.slack*(1-r^2)
  let geometry := fee true m .weak x y z + queryAt 4 x y z + queryAt 4 x z y
  Code.weight B.delaunay * geometry - price*Code.weakP x.x y.x z.x -
    Code.weight B.quartic*Code.weakR x.x y.x z.x

def faceSide (B : Border) (m D W : ℕ) (s : Spot) (x y z : Point) (u : Code) : Code :=
  if s = .weak then Code.credit W u + weak B m x y z
  else Code.faceSide B m D W s x.x y.x z.x u

theorem face_eq (B : Border) (m D W : ℕ) (s : Spot) (x y z : Point) (u : Code) :
    (faceSide B m D W s x y z u).poly = (Code.faceSide B m D W s x.x y.x z.x u).poly := by
  unfold faceSide
  split_ifs with h
  · subst s
    simp only [Code.faceSide,weak,Code.onWeak,add_eq,mul_eq,sub_eq,fee_eq,q_inc0]
  · rfl

def side (E : Extra) (q : ℕ) (i j k : Label) (s : Spot) (x y z : Point) (u : Code) : Code :=
  let m := E.rev i j k
  let a := fun p => Code.weight (E.star k p) *
    (fee p m s x y z - Code.angleCap p (Rank.degree q k))
  a false + a true +
    faceSide (E.rim i j) m (E.transfer.lost i j) (E.transfer.inserted i j) s x y z u -
    (if s = .weak then Extra.order q i j k * Code.credit (E.offset i j) u else 0)

theorem side_eq (E : Extra) (q : ℕ) (i j k : Label) (s : Spot) (x y z : Point) (u : Code) :
    (side E q i j k s x y z u).poly = (E.side q i j k s x.x y.x z.x u).poly := by
  simp only [side,Extra.side,add_eq,mul_eq,sub_eq,fee_eq,face_eq]

def ends (h : ℕ) (p : Option (Fin 3)) (j : Fin 3) (x : Code) : Code :=
  let r := Code.window p j
  let k := 100+32*j.val
  Code.rat 4 1*(x-Code.rat r.1 1000000)*square h 4 k +
    Code.rat 4 1*(Code.rat r.2 1000000-x)*square h 4 (k+16)

def cost (h : ℕ) (p : Option (Fin 3)) (x y z : Code) :=
  if h = 0 then (0:Code)
  else square h 10 0 + ends h p 0 x + ends h p 1 y + ends h p 2 z + square h 1 196*Code.plane x y z

theorem square_poly (v a b : ℕ) : (square v a b).poly = (Code.sq v a b).poly := rfl

theorem cost_eq (h : ℕ) (p : Option (Fin 3)) (x y z : Code) :
    (cost h p x y z).poly = (Code.cost h p x y z).poly := by
  unfold cost Code.cost
  split
  · rfl
  · simp only [ends,Code.ends,add_eq,mul_eq,square_poly]

def expr (E : Extra) (q w : ℕ) (i j k : Label) (p : Option (Fin 3)) :=
  let x := pt w i j 0
  let y := pt w i k 1
  let z := pt w j k 2
  side E q i j k (spot 0 1 p) x y z (Code.axis 0) +
    side E q i k j (spot 1 0 p) y x z (Code.axis 1) +
    side E q j k i (spot 2 0 p) z x y (Code.axis 2) -
    cost (E.localSq i j k p) p x.x y.x z.x

theorem expr_eq (E : Extra) (q w : ℕ) (i j k : Label) (p : Option (Fin 3)) :
    (expr E q w i j k p).poly = E.poly q w i j k p := by
  simp only [expr,Extra.poly,Extra.expr,add_eq,sub_eq,side_eq,cost_eq,pt]

end Rapid

def Extra.fastPack (E : Extra) (P : Params) (g : Marked)
    (i j k : Label) (p : Option (Fin 3)) : Entry :=
  (Rapid.expr E g.q g.word i j k p).pack P

theorem Extra.fastModels (E : Extra) (P : Params) (g : Marked)
    (i j k : Label) (p : Option (Fin 3)) :
    Models P (E.fastPack P g i j k p) (E.poly g.q g.word i j k p) :=
  ((Rapid.expr E g.q g.word i j k p).models P).congr (Rapid.expr_eq E g.q g.word i j k p)

end T22.Labelled.Seal.Marked
#print axioms T22.Labelled.Seal.Marked.Extra.fastModels
