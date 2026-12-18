import T22.MomentMarkNonneg
import T22.RefSixLow
import T22.RefSixRapid

/-! Compressed positive forms. A candidate may use any number of
columns. Lean verifies their degree, sign, and complete coefficient
residual independently, even when the column counts are very small. -/
noncomputable section
namespace T22.Moment.MarkCharge
open T22.Six QuadCharge

structure LowRank where
  f : ℕ
  e : ℕ
  c : ℕ
  v : ℕ
  payload : Certificate

def thin (u k : ℕ) := spread 1 64 (CAP.slot 448 u k)
def broad (u k : ℕ) := spread 2 64 (CAP.slot 1792 u k)

def lowForm (a : ℕ) (b : Branch) (d : LowRank) : Entry :=
  let p := d.payload
  let f := square 2 64 58 d.f (broad p.free)
  let e := Entry.sumF (fun j : Fin 6 => (near a b j).times
    (square 1 64 58 d.e (thin (p.ends.getD j.val 0))))
  let c := cmpdLow (gram a) 64 58 d.c (fun j => thin (p.compound.getD j.val 0))
  let v := Entry.sumF (fun i : Fin 12 => (tip a b i).times
    (positionLow (gram a) 64 58 d.v (fun j => thin (p.positions.getD (4*i.val+j.val) 0))))
  (f.plus e).plus (c.plus v)

def keptForm (a : ℕ) (b : Branch) (p : Certificate) : Entry :=
  let cut := (Entry.integer p.sideMass).times (side (gram a))
  if b = .weak then cut.plus (weakExtras a p) else cut

def lowCharge (a : ℕ) (b : Branch) (d : LowRank) :=
  let p := d.payload
  (Entry.rat 2 (p.count+1)).times
    ((lowForm a b d).plus ((Entry.rat 1 (4^p.bits)).times (keptForm a b p)))

def lowLoss (f : Part4) (b : Branch) (d : LowRank) :=
  (((Entry.rat d.payload.rank (2^52)).times (det (gram f.tags))).minus
    (lowCharge f.tags b d)).minus (termsAt f b)

def quick (u : ℕ) (v : Entry) :=
  Digits.check params params.slots v &&
  Nat.blt (params.slots*v.bound) (Digits.bias params.W-1) &&
  decide (-(u:ℤ)*v.den ≤ 2^52 * Digits.rapid params.W params.slots v.num)

variable {x : Vector6} {A : Quad} {a : ℕ} {b : Branch}

theorem low_square (d n : ℕ) (hd : d ≤ 2) (c : ℕ → ℕ) :
    NN x (square d 64 58 n c) :=
  let ⟨p,hp,he⟩ := square_correct d 64 58 n c hd (by decide) (by decide)
  ⟨p,hp,he x⟩

theorem low_nn (h : Edges x A a b) (p : LowRank) : NN x (lowCharge a b p) := by
  have cut := (natural p.payload.sideMass).times h.minor
  apply NN.times
  · exact (Value.rat _ _ (by positivity)).nn (by positivity)
  apply NN.plus
  · apply NN.plus
    · exact (low_square 2 _ (by decide) _).plus
        (NN.sumF fun j => (near_nn h j).times (low_square 1 _ (by decide) _))
    · apply NN.plus
      · exact cmpdLow_correct (X:=A) h.rep 64 58 p.c (by decide) (by decide) _
      · exact NN.sumF fun i => (tip_nn h i).times
          (positionLow_correct (X:=A) h.rep 64 58 p.v (by decide) (by decide) _)
  apply NN.times
  · exact (Value.rat _ _ (by positivity)).nn (by positivity)
  unfold keptForm
  dsimp only
  split
  · subst b
    exact cut.plus (weak_nn h _)
  · exact cut

theorem quick_bound {e : Entry} {t : ℝ} {u : ℕ}
    (hv : Value x e t) (ha : quick u e = true) (hx : Cube x) :
    -(u:ℝ)/2^52 ≤ t := by
  have ⟨hd',hs⟩ := Bool.and_eq_true_iff.mp ha
  have ⟨hd,hk⟩ := Bool.and_eq_true_iff.mp hd'
  have hs' : -(u:ℝ)*e.den ≤ 2^52 * (Digits.rapid params.W params.slots e.num : ℝ) := by
    exact_mod_cast of_decide_eq_true hs
  obtain ⟨p,hp,rfl⟩ := hv
  have h := Digits.rapid_bound hp Six.sound hd (Nat.blt_eq.mp hk) hx
  have hn : 0 < (e.den:ℝ) := Nat.cast_pos.mpr hp.1
  exact le_of_mul_le_mul_left (by linarith only [h,hs']) hn

def Charged (f : Part4) (b : Branch) :=
  ∀ {x : Vector6} {A : Quad}, Edges x A f.tags b → result x f b ≤ f.units / 2^52

def Done (f : Part4) : Prop :=
  match f.kind with
  | .plain => Charged f .full
  | .split => Charged f .contact ∧ Charged f .weak
  | .inserted => Charged f .weak

theorem low_solved {f : Part4} {b : Branch} (d : LowRank)
    (ok : quick f.units (lowLoss f b d) = true) : Charged f b := by
  intro x A h
  obtain ⟨g,hg,he⟩ := low_nn h d
  have hv : Value x (lowCharge f.tags b d) (MvPolynomial.eval x g) := ⟨g,hg,rfl⟩
  have v := ((Value.rat d.payload.rank (2^52) (by decide)).times (det_zero h.rep)).minus hv
  have hh := quick_bound (v.minus (terms_eq f)) ok h.cube
  rw [mul_zero,zero_sub] at hh
  linarith only [he,hh]

theorem original_solved {f : Part4} {b : Branch} (p : Certificate)
    (ok : approve f.units (loss f b p) = true) : Charged f b :=
  fun h => pass_bound h ⟨p,ok⟩

end T22.Moment.MarkCharge
