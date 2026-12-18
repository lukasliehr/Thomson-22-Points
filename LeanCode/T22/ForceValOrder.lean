import T22.ForceValCode
import T22.ForceCrossOrder

/-! Transfer a sorted test to every orientation of a trio of labels.
The seven-neighbor comparison uses two closed domains for its third side. -/
noncomputable section
namespace T22.ForceVal.Data
open ForceBern
open ForceCross (R det_swap det_rotate)
open Rank.TripleSum (gram)
variable (D : Data)

def adj (a b c : Cl) (mark : Bool) :=
  if a = 2 ∧ b = 0 ∧ c = 0 then (D.mu:ℝ)/2^48 * ((mark.toNat:ℝ)-5/21) else 0

def test (a b c : Cl) (mark : Bool) (x y z : ℝ) :=
  D.share a b c x + D.share a c b y + D.share b c a z -
    D.mixed a b c x y z - D.constant a b c + D.adj a b c mark

def Fixed (a b c : Cl) (s : Span) (mark : Bool) : Prop :=
  ∀ u v t, (D.spans (edge a b)).contains u → (D.spans (edge a c)).contains v →
    s.contains t → 0 ≤ det u v t → 0 ≤ D.test a b c mark u v t

def Ordered (a b c : Cl) (s : Span) (mark all : Bool) : Prop :=
  ∀ u v t, (D.spans (edge a b)).contains u → (D.spans (edge a c)).contains v →
    s.contains t → (D.spans (edge a b)).coord u ≤ (D.spans (edge a c)).coord v →
    (all = true → (D.spans (edge a c)).coord v ≤ s.coord t) →
    0 ≤ det u v t → 0 ≤ D.test a b c mark u v t

theorem test_swap (a b : Cl) (m : Bool) (x y z : ℝ) :
    D.test a b b m x y z = D.test a b b m y x z := by
  unfold test mixed
  ring

theorem test_rotate (m : Bool) (x y z : ℝ) :
    D.test 1 1 1 m x y z = D.test 1 1 1 m y z x := by
  unfold test mixed
  ring

theorem first {a b : Cl} {m : Bool} {s : Span}
    (h : D.Ordered a b b s m false) : D.Fixed a b b s m :=
  fun x y z hx hy hz hd =>
    (le_total ((D.spans (edge a b)).coord x) ((D.spans (edge a b)).coord y)).elim
      (fun he => h _ _ _ hx hy hz he (by simp) hd)
      (fun he => (h _ _ _ hy hx hz he (by simp)
        (hd.trans_eq (det_swap _ _ _))).trans_eq (D.test_swap _ _ _ _ _ _))

theorem sorted {m : Bool} (h : D.Ordered 1 1 1 (D.spans 2) m true)
    {x y z : ℝ} (a : (D.spans 2).contains x) (b : (D.spans 2).contains y)
    (c : (D.spans 2).contains z) (d : 0 ≤ det x y z)
    (e : (D.spans 2).coord x ≤ (D.spans 2).coord y) : 0 ≤ D.test 1 1 1 m x y z :=
  (le_total ((D.spans 2).coord y) ((D.spans 2).coord z)).elim
    (fun f => h x y z a b c e (fun _ => f) d)
    (fun zy => (le_total ((D.spans 2).coord x) ((D.spans 2).coord z)).elim
      (fun xz =>
        (h x z y a c b xz (fun _ => zy)
          (d.trans_eq ((det_rotate _ _ _).trans
            ((det_swap _ _ _).trans (det_rotate _ _ _).symm)))).trans_eq
          ((D.test_rotate m x z y).trans ((D.test_swap _ _ _ z y x).trans
            (D.test_rotate m x y z).symm)))
      (fun zx =>
        (h z x y c a b zx (fun _ => e) (d.trans_eq (det_rotate _ _ _).symm)).trans_eq
          (D.test_rotate m _ _ _)))

theorem all_three {m : Bool} (h : D.Ordered 1 1 1 (D.spans 2) m true) :
    D.Fixed 1 1 1 (D.spans 2) m :=
  fun x y _ a b c d =>
    (le_total ((D.spans 2).coord x) ((D.spans 2).coord y)).elim (D.sorted h a b c d)
      fun he => (D.sorted h b a c (d.trans_eq (det_swap _ _ _)) he).trans_eq
        (D.test_swap _ _ _ _ _ _)

theorem from_fixed {a b c : Cl} (h : D.Fixed a b c (D.spans (edge b c)) false)
    (hn : D.mu = 0 ∨ ¬(a=2 ∧ b=0 ∧ c=0)) : D.Checked a b c :=
  fun Y ha i j k hi hj hk =>
    have ht := h _ _ _ hi hj hk (gram_det ha i j k)
    by rcases hn with hm|hm <;> simpa only [slack,test,adjust,adj,hm,if_false,
      Nat.cast_zero,zero_div,zero_mul,ite_self] using ht

theorem from_both (h₀ : D.Fixed 2 0 0 ⟨-1000,475⟩ false)
    (h₁ : D.Fixed 2 0 0 ⟨475,795⟩ true)
    (e : D.spans 2 = ⟨-1000,795⟩) : D.Checked 2 0 0 :=
  fun Y ha i j k hi hj hk =>
    have h : (-1000:ℝ) ≤ 1000*gram Y j k ∧ 1000*gram Y j k ≤ 795 :=
      by simpa [edge, e, Span.contains] using hk
    have g := gram_det ha i j k
    if hs : (0.475:ℝ) ≤ gram Y j k then
      have t := h₁ _ _ _ hi hj (show (Span.mk 475 795).contains (gram Y j k) by
        norm_num [Span.contains]; constructor <;> linarith [h.2]) g
      by simpa [slack,test,adj,adjust,hs] using t
    else
      have t := h₀ _ _ _ hi hj (show (Span.mk (-1000) 475).contains (gram Y j k) by
        norm_num [Span.contains]; constructor <;> linarith [h.1]) g
      by simpa [slack,test,adj,adjust,hs] using t

theorem code_val (h : ∀ i, 0 < width (D.spans i)) (a b c : Cl)
    (s : Span) (m : Bool) (x y z : ℝ) :
    (Code.triple D a b c s m).val x y z =
      D.test a b c m (ForceBern.arg (D.spans (edge a b)) x)
        (ForceBern.arg (D.spans (edge a c)) y) (ForceBern.arg s z) := by
  simp only [Code.triple, test, Code.mixed_val, Code.share_val D h, Code.axis_val,
    R.val_add,R.val_sub,R.val_mul,R.val_nat,constant,adj]
  split_ifs <;> simp only [R.val_div _ _ (show 0 < (2^48*10^10:ℕ) by decide),
    R.val_div _ _ (show 0 < (2^48:ℕ) by decide),R.val_div _ _ (by decide : 0 < 21),
    R.val_nat,R.val_sub,R.val_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_zero] <;> rfl

variable {D} {a b c : Cl} {s : Span} {m all : Bool} {P : CAP.Bernstein.Params} {X Y d : ℕ}

theorem viaCode (h : ∀ i, 0 < width (D.spans i)) (hd : 0 < d)
    (hi : (Code.triple D a b c s m).agreesR P X d = true)
    {u v t : ℝ} (hx : (D.spans (edge a b)).contains u)
    (hy : (D.spans (edge a c)).contains v) (hz : s.contains t) (hw : 0 < width s)
    (hp : 0 ≤ CAP.Bernstein.pEval P X ((D.spans (edge a b)).coord u)
      ((D.spans (edge a c)).coord v) (s.coord t)) :
    0 ≤ D.test a b c m u v t :=
  have h₀ := (div_nonneg hp (Nat.cast_nonneg d)).trans_eq (R.agreesR_sound hd hi _ _ _).symm
  by simpa only [code_val D h, (Span.param (h _) hx).2,
    (Span.param (h _) hy).2, (Span.param hw hz).2] using h₀

theorem ordered (h : ∀ i, 0 < width (D.spans i)) (hd : 0 < d)
    (hi : (Code.triple D a b c s m).agreesR P X d = true)
    (hs : OrderSign all P X Y)
    (hc : ConeOK P Y d (D.spans (edge a b)) (D.spans (edge a c)) s) :
    D.Ordered a b c s m all :=
  fun _ _ _ hu hv ht h₁ h₂ hh =>
    viaCode h hd hi hu hv ht hc.2.2.2.1 (hs.on_box hc hu hv ht h₁ h₂ hh)

theorem fixed (h : ∀ i, 0 < width (D.spans i)) (hd : 0 < d)
    (hi : (Code.triple D a b c s m).agreesR P X d = true)
    (hs : Sign P X Y)
    (hc : ConeOK P Y d (D.spans (edge a b)) (D.spans (edge a c)) s) :
    D.Fixed a b c s m :=
  fun _ _ _ hu hv ht hh =>
    let ⟨hw,wa,wb,wc,he⟩ := hc
    let ⟨hx,ex⟩ := Span.param wa hu
    let ⟨hy,ey⟩ := Span.param wb hv
    let ⟨hz,ez⟩ := Span.param wc ht
    viaCode h hd hi hu hv ht wc
      (hs _ _ _ hx hy hz (negDet_le hw he (by rw [ex,ey,ez]; exact hh)))

end T22.ForceVal.Data
