import T22.TwoCost
import T22.TwoBorder

/-! The three angular programs are evaluated in the physical coordinates
of the two incident products and then the anchor product. -/
noncomputable section
namespace T22.Two.Program
open ForceBern ForcePlain
open ForceCross (R)
open ForceCross.Code (sigma sigma_val)
open FeeFit (borderR border_val)

def detR (t a b : R) :=
  R.nat 1 + R.nat 2*t*a*b-t^2-a^2-b^2
@[simp] theorem detR_eq (t a b : R) (x y z : ℝ) :
    (detR t a b).val x y z = det (t.val x y z) (a.val x y z) (b.val x y z) := by
  simp [detR,det]

def waveR (x d : R) : ℕ → R × R
  | 0 => (R.nat 1,R.nat 0)
  | k+1 => let r := waveR x d k
           (x*r.1-d*r.2,r.1+x*r.2)

theorem waveR_eq (e d : R) (x y z : ℝ) (k : ℕ) :
    ((waveR e d k).1.val x y z,(waveR e d k).2.val x y z) =
      wave (e.val x y z) (d.val x y z) k := by
  induction k with
  | zero => simp [waveR,wave]
  | succ k ih => simp [waveR,wave,← ih]

def re (w : Witness) (m : Mode) (t a b : R) :=
  (waveR (b-t*a) (detR t a b) m.val).1 * borderR w m 0 a
def im (w : Witness) (m : Mode) (t a b : R) :=
  (waveR (b-t*a) (detR t a b) m.val).2 * borderR w m 1 a

theorem re_eq (w : Witness) (m : Mode) (t a b : R) (x y z : ℝ) :
    (re w m t a b).val x y z = inphase w m (t.val x y z) (a.val x y z) (b.val x y z) := by
  have h := congrArg Prod.fst (waveR_eq (b-t*a) (detR t a b) x y z m.val)
  simp only [R.val_mul,R.val_sub,detR_eq] at h
  simp only [re,R.val_mul,border_val,h,inphase]

theorem im_eq (w : Witness) (m : Mode) (t a b : R) (x y z : ℝ) :
    (im w m t a b).val x y z = outphase w m (t.val x y z) (a.val x y z) (b.val x y z) := by
  have h := congrArg Prod.snd (waveR_eq (b-t*a) (detR t a b) x y z m.val)
  simp only [R.val_mul,R.val_sub,detR_eq] at h
  simp only [im,R.val_mul,border_val,h,outphase]

def cosR (w : Witness) (t a b : R) :=
  let u := normR t
  let v := normR a
  let s := normR b
  R.nat 2*rootR w t a b u v + R.nat 2*rootR w a b t v s + R.nat 2*rootR w b t a s u -
    sigma 16 (fun m => re w m t a b) - sigma 16 (fun m => re w m t b a)

def sinR (w : Witness) (t a b : R) :=
  -(sigma 16 (fun m => im w m t a b) + sigma 16 (fun m => im w m t b a))

theorem cosR_eq (w : Witness) (t a b : R) (x y z : ℝ) :
    (cosR w t a b).val x y z = cosine w (t.val x y z) (a.val x y z) (b.val x y z) := by
  simp only [cosR,cosine,Move.kernel,R.val_add,R.val_mul,R.val_sub,R.val_nat,Nat.cast_ofNat,
    root_val _ _ _ _ (norm_val _ _ _ _) (norm_val _ _ _ _),sigma_val,re_eq]

theorem sinR_eq (w : Witness) (t a b : R) (x y z : ℝ) :
    (sinR w t a b).val x y z = sine w (t.val x y z) (a.val x y z) (b.val x y z) := by
  simp only [sinR,sine,R.val_add,R.val_neg,sigma_val,im_eq]

def blendR (t : R) (g : Witness → R) :=
  let x := R.nat 1000*t - R.nat 435
  let y := R.nat 515 - R.nat 1000*t
  (R.nat 25*y^2 + R.nat 4*x*y)*g w435 + (R.nat 46*x*y+x^2)*g w475 + R.nat 24*x^2*g w515

theorem blendR_eq (t : R) (g : Witness → R) (x y z : ℝ) :
    (blendR t g).val x y z = blend (t.val x y z) fun w => (g w).val x y z := by
  simp [blendR,blend,xw,yw,wt₀,wt₁,wt₂]

def ar (d : R) :=
  let r := R.divide (R.nat 16) 100
  let s := R.divide (R.nat 49) 100
  R.nat 2*r*(d+s^2)+R.nat 2*s*(d+r^2)
def br (d : R) :=
  let r := R.divide (R.nat 16) 100
  let s := R.divide (R.nat 49) 100
  (d+r^2)*(d+s^2)+R.nat 4*r*s*d

def combineR (k : Kind) (p q d : R) :=
  match k with
  | .upper => p*ar d + q*br d
  | .minus => p*ar d - q*br d
  | .plus => p*br d + q*(d*ar d)

theorem combineR_eq (k : Kind) (p q d : R) (x y z : ℝ) :
    (combineR k p q d).val x y z = combine k (p.val x y z) (q.val x y z) (d.val x y z) := by
  cases k <;> simp [combineR,combine,ar,br,A,B,R.val_div _ _ (show 0 < 100 by decide)]

def globalR (k : Kind) :=
  let t := R.onevar 2
  let a := R.onevar 0
  let b := R.onevar 1
  combineR k (blendR t (fun w => cosR w t a b)) (blendR t (fun w => sinR w t a b)) (detR t a b)

theorem globalR_eq (k : Kind) (x y z : ℝ) :
    (globalR k).val x y z = shared k z x y := by
  simp only [globalR,combineR_eq,blendR_eq,cosR_eq,sinR_eq,detR_eq,R.val_var,shared]
  rfl

end T22.Two.Program
