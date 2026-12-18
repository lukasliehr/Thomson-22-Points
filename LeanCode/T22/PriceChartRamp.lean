import T22.PriceChartScalar
import T22.PriceChartRep
import T22.ParamAffine

/-! The residual of a tensor after removing the three linear slopes
is bounded once per cell and sign. Consequently, the three scalar
minima in each cell only require comparisons of six prices per axis. -/
noncomputable section
namespace T22.Price.Chart.Batch
open CAP
open Tri (Vec Index Input)
open T22.Price.Chart.Affine (count addr val packed base widths)
set_option maxRecDepth 6000
set_option maxHeartbeats 1900000

def start (d : Vec) (r : Index) : Fin 5 := if d r < 0 then 1 else 0
def axis (a : Axis) : Fin 5 := ⟨2+a.val, by omega⟩
def p0 (w : Bool) (a : Axis) := w && Nat.beq a.val 0
def p1 (w : Bool) (a : Axis) := w && !(Nat.beq a.val 0)
def ix (w : Bool) (a : Axis) (u : Input) (j : ℕ) :=
  Nat.add (Nat.mul 6 (Edge.index (p0 w a) (p1 w a) j)) u.val

def anchor (w : Bool) (d : Vec) (n : ℕ) := dot d (fun r => val w r (start d r) n)
def slope (w : Bool) (a : Axis) (d : Vec) (n : ℕ) := dot d (fun r => val w r (axis a) n)
def candidate (w : Bool) (a : Axis) (z d : Vec) (u : Input) (n : ℕ) :=
  scalar z (ix w a u (pos w a n)) + (u.val:ℤ) * slope w a d n

def baseWord (w : Bool) (d : Vec) :=
  packedZ (count w) (2^28) (fun r => packed w r (start d r)) d

def slopeWord (w : Bool) (a : Axis) (d : Vec) :=
  packedZ (count w) (2^21) (fun r => packed w r (axis a)) d

def prices (w : Bool) (a : Axis) (z d : Vec) :=
  frcN (words z) fun v =>
    let m := slopeWord w a d
    six (count w) fun u => repeatAxis w a (fun i => take v (ix w a u i)) + (u.val:ℤ)*m

def smallest (w : Bool) (a : Axis) (z d : Vec) (n : ℕ) :=
  least (fun u => candidate w a z d u n)

def admissible (d : Vec) := mass d ≤ 6 * 2^30

variable {d z : Vec} {w : Bool} {a : Axis} {n : ℕ}

theorem start_eq (d : Vec) (r : Index) : base (start d r) = 2^28 :=
  by rw [start]; split <;> rfl

theorem axis_eq (a : Axis) : base (axis a) = 2^21 :=
  by rw [base,if_neg]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)

theorem valid_ix (w : Bool) (a : Axis) (u : Input) (n : ℕ) :
    ix w a u (pos w a n) < 156 :=
  have h := pos_lt w a n
  have hu := u.isLt
  by cases w <;> fin_cases a <;> norm_num [ix,width,p0,p1,Edge.index,Nat.beq_eq,
    Fit.count,Nat.add_eq,Nat.mul_eq,show Nat.beq 1 0 = false from rfl,
    show Nat.beq 2 0 = false from rfl] at h ⊢ <;> omega

theorem signed_bound (w : Bool) (r : Index) (k : Fin 5) (hn : n < count w) :
    |val w r k n| ≤ (base k:ℤ) :=
  have he := (widths w r k).2 n hn
  by rw [val,abs_le]; omega

theorem anchor_bound (hd : admissible d) (hn : n < count w) :
    |anchor w d n| ≤ (6*2^30) * 2^28 :=
  dot_le hd (by norm_num) fun r =>
    by simpa only [start_eq,Nat.cast_pow,Nat.cast_ofNat] using signed_bound w r (start d r) hn

theorem slope_bound (hd : admissible d) (hn : n < count w) (a : Axis) :
    |slope w a d n| ≤ (6*2^30) * 2^21 :=
  dot_le hd (by norm_num) fun r =>
    by simpa only [axis_eq,Nat.cast_pow,Nat.cast_ofNat] using signed_bound w r (axis a) hn

theorem candidate_bound (hd : admissible d) (hz : edgeFits z) (hn : n < count w) (a : Axis) (u : Input) :
    |candidate w a z d u n| ≤ 2^60 + 5*((6*2^30)*2^21) :=
  have hm : |(u.val:ℤ)| ≤ 5 := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
  (abs_add_le _ _).trans (add_le_add (scalar_le hz _ (valid_ix w a u n))
    ((abs_mul _ _).trans_le (mul_le_mul hm (slope_bound hd hn a) (abs_nonneg _) (by norm_num))))

theorem base_eq (w : Bool) (d : Vec) :
    baseWord w d = seq (count w) (anchor w d) := by
  rw [baseWord,exact_dot d (fun r => (widths w r (start d r)).1)]
  apply seq_eq
  intro i _
  simp only [anchor,val,start_eq,Nat.cast_pow,Nat.cast_ofNat]

theorem slope_eq (w : Bool) (a : Axis) (d : Vec) :
    slopeWord w a d = seq (count w) (slope w a d) := by
  rw [slopeWord,exact_dot d (fun r => (widths w r (axis a)).1)]
  apply seq_eq
  intro i _
  simp only [slope,val,axis_eq,Nat.cast_pow,Nat.cast_ofNat]

theorem prices_eq (hd : admissible d) (hz : edgeFits z) (w : Bool) (a : Axis) :
    prices w a z d = seq (count w) (smallest w a z d) :=
  have hc (u : Input) : tight (count w) (candidate w a z d u) :=
    fun n hn => (candidate_bound hd hz hn a u).trans_lt (by decide)
  have he (u : Input) :
      repeatAxis w a (fun i => take (words z) (ix w a u i)) + (u.val:ℤ)*slopeWord w a d =
      seq (count w) (candidate w a z d u) := by
    rw [repeat_eq,slope_eq,← seq_mul,←seq_add]
    exact seq_eq fun n _ => congrArg (· + _) (read hz _ (valid_ix w a u n))
  by unfold prices; exact (congrArg (six (count w)) (funext he)).trans (six_eq hc)

end T22.Price.Chart.Batch
