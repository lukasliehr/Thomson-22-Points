import T22.PriceChartLimited
import T22.PriceChartSpeed
import T22.ChartFitAccurate

/-! Conditional tensor comparison. The same sorted coordinates cover
every retained subinterval. The binary high-bit scan skips the boxes
that do not occur in the selected cell. -/
noncomputable section
namespace T22.Price.Chart.Forest
open CAP CAP.Enum Rank.Labels Batch
open Rank (Label)
open T22.Price.Chart.Affine (count addr)
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

structure Interval where
  lo : ℕ
  hi : ℕ

def slice (L : Limits) (i j : Label) (w r : Bool) : Interval :=
  ⟨Grid.begin w r (L.begin i j),Grid.stop w r (L.stop i j)⟩

def Interval.has (l : Interval) (n : ℕ) := l.lo ≤ n ∧ n < l.hi
def Interval.hit (l : Interval) (n : ℕ) := Nat.ble l.lo n && Nat.blt n l.hi

def widen (w : Bool) (a : Axis) (l : Interval) :=
  if Nat.beq l.lo 0 && Nat.ble (width w a) l.hi then 0
  else (repeatAxis w a (fun i => if l.hit i then 0 else 2^63)).toNat

def pad (w : Bool) (A B C : Interval) (x : ℕ) :=
  Nat.lor x (Nat.lor (widen w 0 A) (Nat.lor (widen w 1 B) (widen w 2 C)))

def price (w : Bool) (A B C : Interval) (g : Tri.Weight) :=
  Rapid.small g && (frcN (Rapid.amount w g) fun x =>
    frcN (pad w A B C x) fun y => Sparse.scan w g y 10 0 (count w))

variable {w : Bool} {A B C : Interval} {n i j k : ℕ} {g : Tri.Weight}

theorem widen_zero (a : Axis) (hn : n < count w) (h : A.has (pos w a n)) :
    slot 64 (widen w a A) n = 0 := by
  have z (i : ℕ) (_ : i < count w) :
      (0:ℤ) ≤ if A.hit (pos w a i) then 0 else 2^63 :=
    by split <;> decide
  have ht (i : ℕ) (_ : i < count w) :
      (if A.hit (pos w a i) then (0:ℤ) else 2^63).toNat < 2^64 :=
    by split <;> decide
  have hh : A.hit (pos w a n) = true :=
    Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr h.1,Nat.blt_eq.mpr h.2⟩
  unfold widen
  split
  · simp [slot_eq]
  · rw [repeat_eq,seq_toNat z,slot_packSum _ _ _ ht n hn]
    simp only [hh,if_true,Int.toNat_zero]

theorem pad_eq (x : ℕ) (hi : i < Fit.count w false) (hj : j < Fit.count false w)
    (hk : k < Fit.count false w) (ha : A.has i) (hb : B.has j) (hc : C.has k) :
    slot 64 (pad w A B C x) (addr w i j k) = slot 64 x (addr w i j k) :=
  let ⟨hn,hx,hy,hz⟩ := bounds hi hj hk
  by
    rw [pad,Tri.Cut.lor_slot,Tri.Cut.lor_slot,Tri.Cut.lor_slot,
        widen_zero 0 hn (hx.symm ▸ ha),widen_zero 1 hn (hy.symm ▸ hb),
        widen_zero 2 hn (hz.symm ▸ hc),Nat.or_zero,Nat.or_zero,Nat.or_zero]

theorem panel_ok (h : price w A B C g = true) (hi : i < Fit.count w false)
    (hj : j < Fit.count false w) (hk : k < Fit.count false w)
    (ha : A.has i) (hb : B.has j) (hc : C.has k) :
    Tri.Nonneg (Tri.panel g w i j k) :=
  let ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hn,hx,hy,hz⟩ := bounds hi hj hk
  have hscan : Sparse.scan w g (pad w A B C (tally w g)) 10 0 (count w) = true :=
    by simpa only [frcN,Rapid.amount_eq] using t
  have e := Sparse.scanned 10 (by cases w <;> decide : count w ≤ 2^10) hscan
    (Nat.zero_le (addr w i j k)) (by simpa using hn)
  e.elim
    (fun h => (Rapid.small_ok s).closes hi hj hk
      (by rw [pad_eq _ hi hj hk ha hb hc] at h; exact h))
    (fun h => Tri.packed_sound hi hj hk (by rw [hx,hy,hz] at h; exact h))

end T22.Price.Chart.Forest
