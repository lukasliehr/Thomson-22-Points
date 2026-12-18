import T22.MomentGateCosts

/-! A scalar term and two weighted sums of three squares in a nonedge
gate. The single variable is the normalized product on the full band. -/
noncomputable section
namespace T22.Labelled.Seal.Gates
open T22.Labelled.Kronecker Entry Factory MvPolynomial

def scalar (n : ℤ) : Entry := rat n 1

theorem scalar_eq (n : ℤ) : Models pairLayout (scalar n) (C (n:ℝ)) :=
  (Models.rat _ 1 (by decide)).congr (by simp)

def x : Entry := variableAt pairLayout 0

def col (c : ℕ) (j : Fin 3) : ℤ × ℤ × ℤ :=
  let p := signed 48 c
  ![(p 0,p 1,p 3),(0,p 2,p 4),(0,0,p 5)] j

def rawCol (c : ℕ) (j : Fin 3) : Entry :=
  let u := col c j
  ((scalar u.1).plus ((scalar u.2.1).times x)).plus
    ((scalar u.2.2).times (((integer 2).times (x.power 2)).minus (integer 1)))

def asCol (c : ℕ) (j : Fin 3) : Poly :=
  let u := col c j
  C (u.1:ℝ) + C (u.2.1:ℝ) * X 0 + C (u.2.2:ℝ) * (2 * X 0 ^ 2 - 1)

theorem col_eq (c : ℕ) (j : Fin 3) : Models pairLayout (rawCol c j) (asCol c j) :=
  ((scalar_eq _).plus ((scalar_eq _).times (Models.variableAt 0))).plus
    ((scalar_eq _).times ((Models.two.times ((Models.variableAt 0).power 2)).minus Models.one))

def mass (z : ℕ) (s : Bool) :=
  let k := if s then 2 else 0
  (CAP.slot 160 z k,CAP.slot 160 z (k+1) + 1)

def rawSquares (z : ℕ) (s : Bool) : Entry :=
  let d := mass z s
  let c := z >>> (if s then 931 else 643)
  (rat d.1 d.2).times (sumF fun j => (rawCol c j).power 2)

def squares (z : ℕ) (s : Bool) : Poly :=
  let d := mass z s
  let c := z >>> (if s then 931 else 643)
  C ((d.1:ℝ)/d.2) * ∑ j, (asCol c j)^2

theorem squares_eq (z : ℕ) (s : Bool) : Models pairLayout (rawSquares z s) (squares z s) :=
  let d := mass z s
  let c := z >>> (if s then 931 else 643)
  have hd : Models pairLayout (rat d.1 d.2) (C ((d.1:ℝ)/d.2)) :=
    (Models.rat _ _ (by exact Nat.succ_pos _)).congr (by simp)
  hd.times (Models.sumF fun j => (col_eq c j).power 2)

theorem squares_nn (z : ℕ) (s : Bool) (a : Vector3) : 0 ≤ eval a (squares z s) := by
  simp only [squares,map_mul,eval_C,map_sum,map_pow]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def lower (u : ℕ) : ℤ × ℕ :=
  if u = 1 then (-439,800) else if u = 2 then (-357,718) else (-1,1)

def upper (u : ℕ) : ℤ := if u = 0 then 115 else if u = 1 then 435 else 475

def lowerVal (u : ℕ) := ((lower u).1:ℝ)/(lower u).2
def upperVal (u : ℕ) := (upper u:ℝ)/1000

theorem lower_eq (u : ℕ) :
    Models pairLayout (rat (lower u).1 (lower u).2) (C (lowerVal u)) :=
  Models.rat _ _ (by unfold lower; split <;> first | decide | split <;> decide)

theorem upper_eq (u : ℕ) : Models pairLayout (rat (upper u) 1000) (C (upperVal u)) :=
  (Models.rat _ _ (by decide : 0 < (1000:ℕ))).congr (by simp [upperVal])

variable (g : Gates) (i j : Label) (k : ℕ)
def skip (g : Gates) (i j : Label) (k : ℕ) :=
  g.code i j k = 0 ∨ Rank.Labels.edge g.q i j = true ∨ 3 ≤ k

instance : Decidable (skip g i j k) := by unfold skip; infer_instance

def left (z : ℕ) := CAP.slot 1 (z >>> 640) 0 = 1
instance (z : ℕ) : Decidable (left z) := by unfold left; infer_instance

def pack : Entry :=
  let z := g.code i j k
  let v := rat (g.cost i j k) (2^96)
  if g.skip i j k then v else
    let u := Rank.common g.q i j - k
    let t := Marked.point g.word i j
    let a := if left z then (integer 1).plus x else t.minus (rat (lower u).1 (lower u).2)
    let b := (rat (upper u) 1000).minus t
    (v.plus (a.times (rawSquares z false))).plus (b.times (rawSquares z true))

def fee : Poly :=
  let z := g.code i j k
  let v := C ((g.cost i j k:ℝ)/2^96)
  if g.skip i j k then v else
    let u := Rank.common g.q i j - k
    let t := (Marked.segment g.word i j).affine 0
    let a := if left z then 1 + X 0 else t - C (lowerVal u)
    let b := C (upperVal u) - t
    v + a * squares z false + b * squares z true

theorem gate_eq : Models pairLayout (g.pack i j k) (g.fee i j k) := by
  have h : Models pairLayout (rat (g.cost i j k) (2^96)) (C ((g.cost i j k:ℝ)/2^96)) :=
    (Models.rat _ _ (by decide : 0 < (2:ℕ)^96)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat])
  unfold pack fee
  dsimp only
  split
  · exact h
  · have p := Marked.point_eq g.word i j
    split
    · exact (h.plus ((Models.one.plus (Models.variableAt 0)).times (squares_eq _ false))).plus
        (((upper_eq _).minus p).times (squares_eq _ true))
    · exact (h.plus ((p.minus (lower_eq _)).times (squares_eq _ false))).plus
        (((upper_eq _).minus p).times (squares_eq _ true))

end T22.Labelled.Seal.Gates
