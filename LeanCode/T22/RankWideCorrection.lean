import T22.RankMarkedRoute
import CAP.Wsos.Cheb

/-! A mixed Chebyshev correction for the narrowest late comparisons.
The integer verifier charges the absolute sum of both signs before
applying the certified monomial residual estimate. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Mixed
open T22.Labelled.Kronecker Entry Factory MvPolynomial CAP
open CAP.Wsos (Params Bd ev kpt chInV chMidV chOutV tV map_chOutV chOutV_abs chOutV_bd tet dsT)
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000

def axisIn (x : ℤ) (j p : ℕ) :=
  Digits.total (fun k => (CAP.slot 44 p k : ℤ) * tV x k) j

def middle (x y : ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0,_,_ => 0
  | j+1,k,p => tV y k * axisIn x (j+1) p + middle x y j (k+1) (p >>> (44*(j+1)))

def outer (x y z : ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0,_,_ => 0
  | j+1,k,p => tV z k * middle x y (j+1) 0 p +
      outer x y z j (k+1) (p >>> (44*((j+1)*(j+2)/2)))

theorem middle_eq (x y : ℤ) : ∀ j k p, middle x y j k p = chMidV 44 x y j k p
  | 0,_,_ => rfl
  | j+1,k,p => by simp only [middle,axisIn,chMidV,chInV,Digits.total_eq,middle_eq x y j]

theorem outer_eq (x y z : ℤ) : ∀ j k p, outer x y z j k p = chOutV 44 x y z j k p
  | 0,_,_ => rfl
  | j+1,k,p => by simp only [outer,chOutV,middle_eq,outer_eq x y z j]

def mass (P : Params) (w : ℕ) :=
  CAP.Wsos.dsum 44 (CAP.mask 44) (CAP.Wsos.nmon P.D) w 0

theorem mass_eq (P : Params) (w : ℕ) : mass P w = dsT 44 (tet (P.D+1)) w := by
  rw [mass,CAP.Wsos.dsum_eq,CAP.Wsos.tet_eq_nmon,Nat.zero_add];rfl

def raw (P : Params) (w : ℕ) : Entry :=
  ⟨1,P.D,mass P w*3^P.D,outer (kpt P 0) (kpt P 1) (kpt P 2) (P.D+1) 0 w⟩

def value (P : Params) (w : ℕ) : Poly :=
  chOutV 44 (X 0) (X 1) (X 2) (P.D+1) 0 w

theorem raw_model (P : Params) (w : ℕ) : Models P (raw P w) (value P w) := by
  refine ⟨by exact Nat.zero_lt_one, chOutV 44 (X 0) (X 1) (X 2) (P.D+1) 0 w, ?_, ?_, ?_⟩
  · simpa only [raw,mass_eq] using! chOutV_bd 44 _ 0 w P.D (Nat.zero_add _).le
  · simp only [ev,map_chOutV,eval_X,raw,outer_eq]
  · simp only [liftZ,map_chOutV,map_X,raw,Nat.cast_one,map_one,one_mul,value]

theorem bounded (P : Params) (w : ℕ) {x : Vector3} (hx : Cube x) :
    |eval x (value P w)| ≤ (mass P w:ℝ) := by
  simpa only [mass_eq,value,map_chOutV,eval_X] using!
    chOutV_abs (hx 0) (hx 1) (hx 2) 44 (P.D+1) 0 w

def part (P : Params) (w n : ℕ) := CAP.slot (44 * CAP.Wsos.nmon P.D) w n
def price (P : Params) (w : ℕ) : Entry :=
  let u := part P w 0
  let v := part P w 1
  (rat 1 (2^60)).times ((integer (mass P u + mass P v)).plus ((raw P u).minus (raw P v)))

def penalty (P : Params) (w : ℕ) : Poly :=
  let u := part P w 0
  let v := part P w 1
  C (1/2^60:ℝ) * (C ((mass P u:ℝ) + mass P v) + (value P u - value P v))

theorem price_model (P : Params) (w : ℕ) : Models P (price P w) (penalty P w) :=
  ((Models.rat _ _ (by decide : 0 < (2:ℕ)^60)).times ((Models.integer _).plus
    ((raw_model _ _).minus (raw_model _ _)))).congr
      (by simp only [penalty,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Int.cast_one,map_add,map_natCast])

theorem penalty_nonneg (P : Params) (w : ℕ) {x : Vector3} (hx : Cube x) :
    0 ≤ eval x (penalty P w) := by
  simp only [penalty,map_mul,map_add,map_sub,eval_C]
  apply mul_nonneg (by positivity)
  have a := (abs_le.mp (bounded P (part P w 0) hx)).1
  have b := (abs_le.mp (bounded P (part P w 1) hx)).2
  linarith only [a,b]

def key (i j k : Label) :=
  i.val + (j.val*(j.val-1))/2 + k.val*(k.val-1)*(k.val-2)/6
def code (g : Marked) (i j k : Label) := pick g.coeff (key i j k)

end T22.Labelled.Seal.Marked.Mixed
