import T22.ForceCntCode
import T22.ForceCrossOrder
import T22.ForceCntOrder
import T22.ForceBernOrderedBox

/-! The symmetric count programs need only two or six chambers, according
to the sorted side tags. This proof transports a sign back to arbitrary
ordered labels. Contacts exactly on the cut use the closed upper box. -/
noncomputable section
namespace T22.ForceCnt.Data
open ForceBern
open ForceCross (R det_swap det_rotate)
variable (D : Data)

def Full (a b : Bool) : Prop :=
  ∀ u v t, D.Compare ⟨a,u⟩ ⟨a,v⟩ ⟨b,t⟩

def Chamber (a b all : Bool) : Prop :=
  ∀ u v t, (box a).contains u → (box a).contains v → (box b).contains t →
    (box a).coord u ≤ (box a).coord v →
    (all = true → (box a).coord v ≤ (box b).coord t) →
    0 ≤ det u v t → 0 ≤ D.slack ⟨a,u⟩ ⟨a,v⟩ ⟨b,t⟩

theorem rotate (x y z : Side) : D.slack x y z = D.slack y z x :=
  (D.swap12 x y z).trans (D.swap23 y x z)

variable {D} {a b all : Bool}

theorem viaCode {P : CAP.Bernstein.Params} {X Y d : ℕ} (hd : 0 < d)
    (hi : (Code.triple D a b).agreesR P X d = true)
    (hs : OrderSign all P X Y)
    (hc : ConeOK P Y d (box a) (box a) (box b)) :
    D.Chamber a b all :=
  fun u v t hu hv ht h₁ h₂ hh =>
    have hp := hs.on_box hc hu hv ht h₁ h₂ hh
    have h₀ := (div_nonneg hp (Nat.cast_nonneg d)).trans_eq (R.agreesR_sound hd hi _ _ _).symm
    by simpa only [Code.triple_val,(Span.param (width a) hu).2,
      (Span.param (width a) hv).2,(Span.param (width b) ht).2] using h₀

theorem ordered_pair (e : all = true → b = a) (h : D.Chamber a b all)
    {x y z : ℝ} (hx : (box a).contains x) (hy : (box a).contains y) (hz : (box b).contains z)
    (hd : 0 ≤ det x y z) (he : (box a).coord x ≤ (box a).coord y) :
    0 ≤ D.slack ⟨a,x⟩ ⟨a,y⟩ ⟨b,z⟩ :=
  if hfull : all = true then
    by
      have hba := e hfull
      subst b
      exact (le_total ((box a).coord y) ((box a).coord z)).elim
        (fun yz => h _ _ _ hx hy hz he (fun _ => yz) hd)
        (fun zy => (le_total ((box a).coord x) ((box a).coord z)).elim
          (fun xz => (h _ _ _ hx hz hy xz (fun _ => zy)
            (hd.trans_eq (show det x y z = det x z y by unfold det; ring))).trans_eq
              (D.swap23 _ _ _))
          (fun zx => (h _ _ _ hz hx hy zx (fun _ => he)
            (hd.trans_eq (det_rotate _ _ _).symm)).trans_eq (D.rotate _ _ _)))
  else h _ _ _ hx hy hz he (fun h => (hfull h).elim) hd

theorem fromOrder (e : all = true → b = a) (h : D.Chamber a b all) : D.Full a b :=
  fun x y z hx hy hz hd =>
    (le_total ((box a).coord x) ((box a).coord y)).elim
      (ordered_pair e h hx hy hz hd)
      (fun he => (ordered_pair e h hy hx hz
        (show 0 ≤ det y x z from (show 0 ≤ det x y z from hd).trans_eq (det_swap _ _ _)) he).trans_eq
          (D.swap12 _ _ _))

theorem finish (h0 : D.Full false false) (h1 : D.Full false true)
    (h2 : D.Full true false) (h3 : D.Full true true) : D.Checked :=
  D.checked_of_ordered fun x y z hxy hyz => by
    rcases x with ⟨a,u⟩
    rcases y with ⟨b,v⟩
    rcases z with ⟨c,t⟩
    cases a <;> cases b <;> cases c <;> first
      | exact h0 _ _ _
      | exact h1 _ _ _
      | exact h3 _ _ _
      | exact D.compare12 (D.compare23 (h2 _ _ _))
      | exact (by decide : ¬ (1:ℕ) ≤ 0) hxy |>.elim
      | exact (by decide : ¬ (1:ℕ) ≤ 0) hyz |>.elim

end T22.ForceCnt.Data
