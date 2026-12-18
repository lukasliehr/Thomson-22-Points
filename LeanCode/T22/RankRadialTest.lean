import T22.RankRadialPoly

/-!
# Exact comparison of a radial proposal
The potential and derivative comparisons use the positive chord r. The
multiplier reaches a bound at a domain endpoint, so its test uses the
scaled squared chord instead, with an exact integer interval.
-/
noncomputable section
namespace T22.Rank.Radial

def dilation : Coeff → Coeff
  | [] => []
  | a::l => (a * 1000000^(l.length + 1)) :: dilation l

theorem dilation_eq (r : ℝ) (p : Coeff) :
    eval (1000000*r) (dilation p) = 1000000^p.length * eval r p := by
  induction p with
  | nil => simp [dilation,eval]
  | cons a p ih =>
    simp only [dilation,eval,ih,List.length_cons,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_succ]
    ring

def lo (e : Bool) : ℕ := if e then 180231924560684 else 288426022820371
def hi (e : Bool) : ℕ := if e then 324618148265193 else 562949953421312
def minSq (e : Bool) : ℕ := if e then 410000 else 1050000
def maxSq (e : Bool) : ℕ := if e then 1330044 else 4000000

def goodChord (e : Bool) (r : ℝ) : Prop :=
  0 < r ∧ minSq e ≤ 1000000*r^2 ∧ 1000000*r^2 ≤ maxSq e

theorem bounds {r : ℝ} {e : Bool} (h : goodChord e r) :
    (lo e : ℝ) / 2^48 ≤ r ∧ r ≤ (hi e : ℝ) / 2^48 := by
  have hl : ((lo e : ℝ)/2^48)^2 ≤ minSq e / 1000000 := by cases e <;> norm_num [lo,minSq]
  have hu : maxSq e / (1000000 : ℝ) ≤ ((hi e : ℝ)/2^48)^2 := by cases e <;> norm_num [hi,maxSq]
  exact ⟨le_of_sq_le_sq (by linarith only [hl,h.2.1]) h.1.le,
    le_of_sq_le_sq (by linarith only [hu,h.2.2]) (by positivity)⟩

abbrev over (e : Bool) (p : Coeff) (z : Sign) : Bool := accepts (lo e) (hi e) p z

def overSq (e : Bool) (p : Coeff) (z : Sign) : Bool :=
  accepts (minSq e * 2^48) (maxSq e * 2^48) (dilation p) z

theorem over_sound {e : Bool} {p : Coeff} {z : Sign} {r : ℝ}
    (h : over e p z = true) (ht : goodChord e r) : 0 ≤ eval r p :=
  accepts_sound h (bounds ht).1 (bounds ht).2

theorem overSq_sound {e : Bool} {p : Coeff} {z : Sign} {r : ℝ}
    (h : overSq e p z = true) (ht : goodChord e r) : 0 ≤ eval (r^2) p :=
  have h1 (n : ℕ) : (((n * 2^48 : ℕ) : ℝ) / 2^48) = n := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by norm_num)]
  have hk := accepts_sound h ((h1 _).trans_le ht.2.1) (ht.2.2.trans_eq (h1 _).symm)
  nonneg_of_mul_nonneg_right (hk.trans_eq (dilation_eq _ _)) (by positivity)

structure Row where
  d : ℕ
  s : Coeff
  h : Coeff
  q : Coeff
  cap : ℤ
  err : ℤ

structure Proof where
  cost : Sign
  lower : Sign
  upper : Sign
  neg : Sign
  pos : Sign

def Row.cost (a : Row) :=
  plus [2*a.d] (plus (plus (scale 4 (stretch a.s)) (0::0::scale (-1) (stretch a.s)))
                       (0::scale (-2) (stretch a.h)))

def Row.lower (a : Row) := plus [a.d] (0::0::0::scale (-1) (stretch (plus [-a.err] a.q)))
def Row.upper (a : Row) := plus [-(a.d : ℤ)] (0::0::0::stretch (plus [a.err] a.q))

def check (e : Bool) (a : Row) (p : Proof) : Bool :=
  decide (0 < a.d) && (over e a.cost p.cost && (over e a.lower p.lower &&
    (over e a.upper p.upper && (overSq e (plus [a.cap] a.s) p.neg &&
      overSq e (plus [a.cap] (scale (-1) a.s)) p.pos))))

def certified (e : Bool) (a : Row) := ∃ p, check e a p = true

end T22.Rank.Radial

