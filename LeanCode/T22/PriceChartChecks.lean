import T22.PriceChartGate
import T22.ParamTensorPrice

/-! Try the affine lower bound on all grid cells at once. Only cells
whose guard bit is zero need an exact tensor comparison. -/
noncomputable section
namespace T22.Price.Chart.Batch
open CAP CAP.Enum Rank.Labels Strong
open T22.Price.Chart.Affine (count addr)
open Tri (Weight)

def details (w : Bool) (g : Weight) (x : ℕ) :=
  allBelow (fun i => allBelow (fun j => allBelow (fun k =>
      Nat.ble (2^63) (slot 64 x (addr w i j k)) || Tri.packed w g i j k)
      (Fit.count false w)) (Fit.count false w)) (Fit.count w false)

def check (w : Bool) (g : Weight) :=
  small g && frcN (tally w g) fun x => allHigh w x || details w g x

def rig (q : ℕ) (d : Detail) (j k : Vertex) :=
  if Nat.blt j.val k.val && edge q j k then
    allV fun i => !(face q i j k) ||
      ((!Nat.blt i.val j.val || check false (d.weight q i j k false)) &&
        (Nat.beq (Speed.degree q j) 4 || Nat.beq (Speed.degree q k) 4 ||
         check true (d.weight q i j k true)))
  else true

def run (q : ℕ) (d : Detail) := allPairs (rig q d)

def Refine := ∀ {w : Bool} {g : Weight} {i j k : ℕ},
  i < Fit.count w false → j < Fit.count false w → k < Fit.count false w →
    Tri.packed w g i j k = true → Tri.Nonneg (Tri.panel g w i j k)

variable {w : Bool} {g : Weight} {q : ℕ} {d : Detail} {j k : Vertex}

theorem check_ok (h : Refine) (e : check w g = true) : Tri.Valid g w :=
  let ⟨s,t⟩ := Bool.and_eq_true_iff.mp e
  have hs := safe s
  ((Bool.or_eq_true _ _).mp t).elim (safe_all hs)
    (fun r => fun i j k hi hj hk =>
      have he := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp ((allBelow_iff _ _).mp r i hi) j hj) k hk
      ((Bool.or_eq_true _ _).mp he).elim (hs.closes hi hj hk) (h hi hj hk))

theorem tested (h : Refine) (hq : q < 2^234) (e : run q d = true) : Ordered d q :=
  fun i j k lt hf w hw hx =>
    have he := (Bool.and_eq_true_iff.mp hf).2
    have r := allPairs_sound e j k
    have g : (Nat.blt j.val k.val && edge q j k) = true :=
      Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr lt,he⟩
    by
      rw [rig,if_pos g] at r
      have t := allV_sound r i
      simp only [hf,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
        Speed.degree_eq hq,Nat.beq_eq] at t
      cases w
      · exact check_ok h (t.1.resolve_left (fun x => Bool.false_ne_true (x.symm.trans
          (Nat.blt_eq.mpr (hx rfl)))))
      · exact check_ok h (t.2.resolve_left (fun x => x.elim (hw rfl).1 (hw rfl).2))

theorem closed {addr : ℕ} (hc : Fit.Accurate) (h : Refine)
    (e : d.valid q addr = true) (t : run q d = true) : Cell.Closed q Cell.start :=
  have hg := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).1).1
  complete hc e (tested h ((Nat.blt_eq.mp hg).trans_eq (Nat.one_shiftLeft _)) t)

end T22.Price.Chart.Batch
