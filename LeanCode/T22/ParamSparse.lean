import T22.PriceChartGate
import T22.ParamTensorPacked

/-! Scan the high bits by bisection. A completely marked interval is
closed by one packed comparison. Only unmarked boxes reach subdivision. -/
noncomputable section
namespace T22.Price.Chart.Batch.Sparse
open CAP CAP.Enum Rank.Labels Strong
open T22.Price.Chart.Affine (count addr)
open Tri (Weight)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

def clear (x lo n : ℕ) :=
  Nat.beq (Nat.land (Nat.shiftRight x (Nat.mul 64 lo)) (hi n)) (hi n)

def scan (w : Bool) (g : Weight) (x : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun lo n => clear x lo n || Tri.packed w g (pos w 0 lo) (pos w 1 lo) (pos w 2 lo))
    (fun _ rec' lo n => clear x lo n ||
      (let t := Nat.div n 2
       rec' lo t && rec' (Nat.add lo t) (Nat.sub n t)))

def check (w : Bool) (g : Weight) :=
  small g && frcN (tally w g) fun x => scan w g x 10 0 (count w)

def rig (q : ℕ) (d : Detail) (j k : Vertex) :=
  if Nat.blt j.val k.val && edge q j k then
    allV fun i => !(face q i j k) ||
      ((!Nat.blt i.val j.val || check false (d.weight q i j k false)) &&
        (Nat.beq (Speed.degree q j) 4 || Nat.beq (Speed.degree q k) 4 ||
         check true (d.weight q i j k true)))
  else true

def run (q : ℕ) (d : Detail) := allPairs (rig q d)

variable {w : Bool} {g : Weight} {q : ℕ} {d : Detail} {x lo n i : ℕ}

theorem clear_ok (h : clear x lo n = true) (hl : lo ≤ i) (hu : i < lo+n) :
    Nat.ble (2^63) (slot 64 x i) = true := by
  have ht : Nat.land (Nat.shiftRight x (Nat.mul 64 lo)) (hi n) = hi n := Nat.eq_of_beq_eq_true h
  have he := congrArg (fun a => slot 64 a (i-lo)) ht
  have hs : slot 64 (hi n) (i-lo) = 2^63 := by
    rw [high,slot_packSum _ _ _ (fun _ _ => by decide) _ (by omega)]
  change slot 64 (Nat.land (Nat.shiftRight x (Nat.mul 64 lo)) (hi n)) (i-lo) = _ at he
  rw [Tri.Cut.land_slot,hs,Nat.shiftRight_eq,Nat.shiftRight_eq_div_pow,Nat.mul_eq,
    slot_div,Nat.add_sub_of_le hl] at he
  exact Nat.ble_eq.mpr (he.symm.le.trans Nat.and_le_left)

theorem scanned (k : ℕ) (hn : n ≤ 2^k) (h : scan w g x k lo n = true)
    (hl : lo ≤ i) (hu : i < lo+n) :
    Nat.ble (2^63) (slot 64 x i) = true ∨
      Tri.packed w g (pos w 0 i) (pos w 1 i) (pos w 2 i) = true := by
  induction k generalizing lo n with
  | zero =>
    change (clear x lo n || Tri.packed w g (pos w 0 lo) (pos w 1 lo) (pos w 2 lo)) = true at h
    have eq : lo = i := by norm_num at hn; omega
    exact ((Bool.or_eq_true _ _).mp h).imp (fun he => clear_ok he hl hu) (fun he => by rw [←eq]; exact he)
  | succ k ih =>
    change (clear x lo n || (scan w g x k lo (n/2) &&
      scan w g x k (lo+n/2) (n-n/2))) = true at h
    rw [pow_succ] at hn
    rcases (Bool.or_eq_true _ _).mp h with he|he
    · exact Or.inl (clear_ok he hl hu)
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp he
    rcases lt_or_ge i (lo+n/2) with hx|hx
    · exact ih (by omega) a hl hx
    · exact ih (by omega) b hx (by omega)

theorem check_ok (h : check w g = true) : Tri.Valid g w := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp h
  rw [Tri.Cut.forced] at hc
  intro i j k h₁ h₂ h₃
  obtain ⟨ha,hb,hu,hv⟩ := bounds h₁ h₂ h₃
  rcases scanned 10 (by cases w <;> decide) hc (Nat.zero_le _) (by rw [zero_add]; exact ha) with e|e
  · exact (safe hs).closes h₁ h₂ h₃ e
  · rw [hb,hu,hv] at e
    exact Tri.packed_sound h₁ h₂ h₃ e

theorem tested (hq : q < 2^234) (e : allPairs (rig q d) = true) : Ordered d q :=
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
      · exact check_ok (t.1.resolve_left (fun x => Bool.false_ne_true (x.symm.trans
          (Nat.blt_eq.mpr (hx rfl)))))
      · exact check_ok (t.2.resolve_left (fun x => x.elim (hw rfl).1 (hw rfl).2))

theorem closed {addr : ℕ} (hc : Fit.Accurate) (e : d.valid q addr = true)
    (t : run q d = true) : Cell.Closed q Cell.start :=
  have hg := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).1).1
  complete hc e (tested ((Nat.blt_eq.mp hg).trans_eq (Nat.one_shiftLeft _)) t)

end T22.Price.Chart.Batch.Sparse
#print axioms T22.Price.Chart.Batch.Sparse.tested
