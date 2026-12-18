import T22.ForceBernTransfer
import T22.ForcePropose

/-! Checking each translated coordinate separately limits memory usage during kernel reduction. -/
namespace T22.ForceBern
open CAP CAP.Bernstein

noncomputable def descent1 (P : Params) :=
  desc P.n (vs1 P) (msk1 P) P.c1 P.w1 P.o1 P.q1
noncomputable def ascent1 (P : Params) := asc P.n (vs1 P) (msk1 P)
noncomputable def descent2 (P : Params) :=
  desc P.n (vs2 P) (msk2 P) P.c2 P.w2 P.o2 P.q2
noncomputable def ascent2 (P : Params) := asc P.n (vs2 P) (msk2 P)
noncomputable def descent3 (P : Params) :=
  desc P.n (vs3 P) (msk3 P) P.c3 P.w3 P.o3 P.q3
noncomputable def ascent3 (P : Params) := asc P.n (vs3 P) (msk3 P)
def initial (P : Params) := Nat.mul (Nat.shiftLeft 1 (Nat.sub P.aH 1)) (ones P.V (cube P.n))

theorem down {P : Params} {d e : ℕ} {a b c : ℕ × ℕ}
    (he : initial P = e) (ha : descent1 P (d,e) = a) (hb : descent2 P a = b)
    (hc : descent3 P b = c) : root P d = c :=
  (congrArg (fun z => descent3 P (descent2 P (descent1 P (d,z)))) he).trans
    ((congrArg (fun z => descent3 P (descent2 P z)) ha).trans
      ((congrArg (descent3 P) hb).trans hc))

theorem up {P : Params} {d a b c : ℕ}
    (ha : ascent1 P d = a) (hb : ascent2 P a = b)
    (hc : ascent3 P b = c) : asc3 P d = c :=
  (congrArg (fun z => ascent3 P (ascent2 P z)) ha).trans
      ((congrArg (ascent3 P) hb).trans hc)

noncomputable def firstOk (P : Params) (d : ℕ) :=
  Nat.ble 1 P.V && Nat.ble P.n P.V && Nat.ble P.th 1 && Nat.ble 1 P.q1 &&
  Nat.ble 1 P.q2 && Nat.ble 1 P.q3 && dataOk P d &&
  Nat.blt (rootBound P) (Nat.shiftLeft 1 (Nat.sub P.V 1)) && fits P

def ok (P : Params) (a : ℕ) :=
  CAP.UniPos.geTest P.V (cube P.n) (Nat.mul P.A (binomJ P)) a

def combined (P : Params) (a b : ℕ) :=
  Nat.add a (Nat.sub (Nat.mul P.A (binomJ P)) b)

theorem certify {P : Params} {d a b x y : ℕ} {r : Compression} {v : ℕ}
    (hr : root P d = (x,y))
    (ha : asc3 P x = a) (hb : asc3 P y = b)
    (ht : firstOk P d = true) (hu : ok P a = true) (hw : ok P b = true)
    (h : dominates P r (combined P a b) v = true) :
    rootOk P d = true ∧ dominates P r (rootX P d) v = true :=
  have hp : rootP P d = a := (congrArg (fun z : ℕ × ℕ => asc3 P z.1) hr).trans ha
  have hn : rootN P d = b := (congrArg (fun z : ℕ × ℕ => asc3 P z.2) hr).trans hb
  ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨ht, (congrArg (ok P) hp).trans hu⟩, (congrArg (ok P) hn).trans hw⟩,
    (congrArg (fun z => dominates P r z v) (congrArg₂ (combined P) hp hn)).trans h⟩

end T22.ForceBern
