import T22.RefPacked
import CAP.Wsos.Layout

noncomputable section
namespace T22.Labelled.Kronecker
open MvPolynomial
open CAP.Wsos (Params LayoutInj kron_zero ev)

def pairs : Params := ⟨2400,22,484,10165,21,0,0,0,0,0,0,0,0,0,0⟩
def triples : Params := ⟨560,56,66,661,10,0,0,0,0,0,0,0,0,0,0⟩

structure Sound (P : Params) : Prop where
  layout : LayoutInj P.D P.k1 P.k2
  first : 1 ≤ P.k1
  second : P.k1 ≤ P.k2
  size : P.k2 * P.D < P.slots
  width : 1 ≤ P.W

theorem pairs_sound : Sound pairs :=
  have h : LayoutInj 21 22 484 := fun a b c a' b' c' h h' he =>
    have h₀ : a = a' := by omega
    have h₁ : b = b' := by omega
    ⟨h₀,h₁, by omega⟩
  ⟨h, by decide, by decide, by decide, by decide⟩

theorem triples_sound : Sound triples :=
  ⟨CAP.Wsos.layoutInj_10, by decide, by decide, by decide, by decide⟩

def Entry.verify (a : Entry) (P : Params) : Bool :=
  Nat.ble a.deg P.D && Nat.blt a.bound (2^(P.W - 1)) && (a.num == 0)

def Entry.sumF {n : ℕ} [NeZero n] (f : Fin n → Entry) : Entry :=
  Entry.total (fun i => f (Fin.ofNat n i)) n

theorem Models.sumF {P : Params} {n : ℕ} [NeZero n] {f : Fin n → Entry} {q : Fin n → Poly}
    (h : ∀ i, Models P (f i) (q i)) :
    Models P (Entry.sumF f) (∑ i, q i) :=
  have e := (Fin.sum_univ_eq_sum_range (fun i => q (Fin.ofNat n i)) n).symm
  (Models.total (q := fun i => q (Fin.ofNat n i)) n (fun i _ => h (Fin.ofNat n i))).congr
    (by simpa only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self] using e)

theorem Models.verify {P : Params} {a : Entry} {p : Poly}
    (h : Models P a p) (hs : Sound P) (ok : a.verify P = true) : p = 0 :=
  let ⟨hd,F,hb,he,hl⟩ := h
  have k := Bool.and_eq_true_iff.mp ok
  have k' := Bool.and_eq_true_iff.mp k.1
  have deg : a.deg ≤ P.D := Nat.ble_eq.mp k'.1
  have bound : a.bound < 2^(P.W-1) := Nat.blt_eq.mp k'.2
  have hz : ev P F = 0 := he.trans (eq_of_beq k.2)
  have heq : F = 0 := kron_zero P hs.layout hs.first hs.second hs.size hs.width
    (hb.mono le_rfl deg) bound (by rw [hz])
  have eq : C (a.den : ℝ) * p = 0 := hl.symm.trans ((congrArg liftZ heq).trans (map_zero _))
  (mul_eq_zero.mp eq).resolve_left (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne'))

end T22.Labelled.Kronecker
