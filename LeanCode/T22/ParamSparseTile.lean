import T22.PriceChartSpeed

/-! Recover the six prices of a single box from the same scalar words
already used by the affine pass. All three ambient axes and the angular
column use signed packed arithmetic. -/
noncomputable section
namespace T22.Price.Chart.Batch.Focus
open CAP Finset
open Tri (Weight Vec Index Input)
open Tri.Patch (selector Direction)
open T22.Price.Chart.Affine (count)
set_option maxRecDepth 14000
set_option maxHeartbeats 750000
set_option Elab.async false

def lane (a : Direction) (x j : ℕ) :=
  Lanes.add fun r : Input =>
    Nat.mul (slot 64 x (Nat.add (Nat.mul 6 j) r.val)) (selector a r)

def lifted (a : Direction) (x j : ℕ) :=
  Int.sub (.ofNat (lane a x j)) (repeatZ 216 (2^62))

def patch (w : Bool) (g : Weight) (x y z i j k : ℕ) :=
  let c := Rapid.direct 216 268435456 (Fit.column w i j k) g.d
  (repeatZ 216 (2^63+Rapid.fixed g) + lifted 0 x (Edge.index w false i) +
    lifted 1 y (Edge.index false w j) + lifted 2 z (Edge.index false w k) + c).toNat

def seek (w : Bool) (g : Weight) (x y z v : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun lo n => Sparse.clear v lo n ||
      Tri.passes (patch w g x y z (pos w 0 lo) (pos w 1 lo) (pos w 2 lo)))
    (fun _ rec' lo n => Sparse.clear v lo n ||
      (let t := Nat.div n 2
       rec' lo t && rec' (Nat.add lo t) (Nat.sub n t)))

def withPrices (w : Bool) (g : Weight) (v fuel lo n X Y Z : ℕ) :=
  Sparse.clear v lo n ||
    frcN X fun x => frcN Y fun y => frcN Z fun z => seek w g x y z v fuel lo n

theorem withPrices_eq (w : Bool) (g : Weight) (v fuel lo n X Y Z : ℕ) :
    withPrices w g v fuel lo n X Y Z =
      (Sparse.clear v lo n || seek w g X Y Z v fuel lo n) := rfl

def scheduled (w : Bool) (g : Weight) (v fuel lo n : ℕ) :=
  withPrices w g v fuel lo n (Rapid.scalarN g.a) (Rapid.scalarN g.b) (Rapid.scalarN g.c)

def scan (w : Bool) (g : Weight) (v : ℕ) := scheduled w g v 10 0 (count w)

theorem lane_eq (a : Direction) (x j : ℕ) :
    (lane a x j:ℤ) =
      seq 216 (fun i => (slot 64 x (6*j+(Tri.Patch.pos a i).val):ℤ)) := by
  have hs (r : Input) :
      (slot 64 x (6*j+r.val):ℤ) * (selector a r:ℤ) =
      seq 216 (fun i => (slot 64 x (6*j+r.val):ℤ) *
        (if Tri.Patch.pos a i = r then 1 else 0)) := by
    rw [Tri.Patch.selector_eq,seq_mul]
  simp only [lane,Lanes.add_spec,Nat.add_eq,Nat.mul_eq,Nat.cast_sum,Nat.cast_mul,hs,←seq_sum]
  apply seq_eq
  intro i _
  simp [mul_ite]

theorem lifted_eq {z : Vec} (h : edgeFits z) (a : Direction) (j : ℕ)
    (hj : j < 26) : lifted a (Rapid.scalarN z) j = Tri.Patch.axis a z j := by
  change (lane a (Rapid.scalarN z) j : ℤ) - repeatZ 216 (2^62) = _
  rw [Rapid.scalar_eq,lane_eq,Tri.Patch.axis_eq,←seq_const,←seq_sub]
  exact seq_eq fun i _ => read h _ (by have := (Tri.Patch.pos a i).isLt; omega)

theorem budget {g : Weight} (h : Safe g) : Tri.Patch.budget g < 2^63 := by
  obtain ⟨a,b,c,d,f⟩ := h
  unfold Tri.Patch.budget
  unfold constant at f
  unfold edgeFits at a b c
  unfold admissible at d
  linarith only [a,b,c,d,f]

theorem patch_eq {w : Bool} {g : Weight} (h : Safe g) {i j k : ℕ}
    (hi : i < Fit.count w false) (hj : j < Fit.count false w) (hk : k < Fit.count false w) :
    patch w g (Rapid.scalarN g.a) (Rapid.scalarN g.b) (Rapid.scalarN g.c) i j k =
      Tri.Patch.biased w g i j k := by
  have he {u v : Bool} {i : ℕ} (hv : i < Fit.count u v) : Edge.index u v i < 26 := by
    cases u <;> cases v <;> norm_num [Fit.count,Edge.index] at * <;> omega
  rw [patch,lifted_eq h.a _ _ (he hi),lifted_eq h.b _ _ (he hj),lifted_eq h.c _ _ (he hk),
    Rapid.direct_eq,Rapid.fixed_eq,Tri.Patch.biased,Tri.Patch.word]
  unfold constant repeatZ
  congr 1
  ring

theorem seek_eq {w : Bool} {g : Weight} (h : Safe g) (v t lo n : ℕ) :
    seek w g (Rapid.scalarN g.a) (Rapid.scalarN g.b) (Rapid.scalarN g.c) v t lo n =
      Sparse.scan w g v t lo n := by
  induction t generalizing lo n with
  | zero =>
    have hx : pos w 0 lo < Fit.count w false := pos_lt w 0 lo
    have hy : pos w 1 lo < Fit.count false w := pos_lt w 1 lo
    have hz : pos w 2 lo < Fit.count false w := pos_lt w 2 lo
    change (Sparse.clear v lo n || Tri.passes (patch w g (Rapid.scalarN g.a) (Rapid.scalarN g.b)
      (Rapid.scalarN g.c) (pos w 0 lo) (pos w 1 lo) (pos w 2 lo))) =
      (Sparse.clear v lo n || Tri.packed w g (pos w 0 lo) (pos w 1 lo) (pos w 2 lo))
    rw [patch_eq h hx hy hz,Tri.packed,decide_eq_true (budget h),Bool.true_and,Tri.Cut.forced]
  | succ t ih =>
    change (Sparse.clear v lo n ||
      (seek w g (Rapid.scalarN g.a) (Rapid.scalarN g.b) (Rapid.scalarN g.c) v t lo (n/2) && seek w g (Rapid.scalarN g.a) (Rapid.scalarN g.b) (Rapid.scalarN g.c) v t (lo+n/2) (n-n/2))) =
      (Sparse.clear v lo n ||
      (Sparse.scan w g v t lo (n/2) && Sparse.scan w g v t (lo+n/2) (n-n/2)))
    rw [ih,ih]

theorem fold (x y : Bool) : (x || (x || y)) = (x || y) := by cases x <;> rfl

theorem clear_again (w : Bool) (g : Weight) (v t lo n : ℕ) :
    (Sparse.clear v lo n || Sparse.scan w g v (t+1) lo n) = Sparse.scan w g v (t+1) lo n :=
  fold (Sparse.clear v lo n) (Sparse.scan w g v t lo (n/2) &&
    Sparse.scan w g v t (lo+n/2) (n-n/2))

theorem scheduled_eq {w : Bool} {g : Weight} (h : Safe g) (v t lo n : ℕ) :
    scheduled w g v (t+1) lo n = Sparse.scan w g v (t+1) lo n := by
  refine (withPrices_eq w g v (t+1) lo n (Rapid.scalarN g.a) (Rapid.scalarN g.b)
    (Rapid.scalarN g.c)).trans ?_
  exact (congrArg (fun z => Sparse.clear v lo n || z)
      (seek_eq (w := w) h v (t+1) lo n)).trans (clear_again w g v t lo n)

theorem scan_eq {w : Bool} {g : Weight} (h : Safe g) (v : ℕ) :
    scan w g v = Sparse.scan w g v 10 0 (count w) :=
  scheduled_eq (w := w) h v 9 0 (count w)

end T22.Price.Chart.Batch.Focus
#print axioms T22.Price.Chart.Batch.Focus.scan_eq
