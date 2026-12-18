import T22.JetGrid

/-! Sparse exceptions in a 64-bit broadcast. Isolate a single
missing guard bit. Division modulo (2^64−1)^2 recovers its lane.
The index selector is only a search heuristic in the proof. We set
a guard only after its exact tensor has passed. -/
noncomputable section
namespace T22.Price.Chart.Batch.JetPick
open CAP
open T22.Price.Chart.Affine (count)
open Tri (Weight)
open Focus (patch)
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option Elab.async false

def single (x : ℕ) := Nat.land x (Nat.xor (Nat.sub x 1) x)
def selected (x : ℕ) :=
  let base := 18446744073709551615
  Nat.div (Nat.mod (Nat.shiftRight (single x) 63) (Nat.mul base base)) base
def bit (i : ℕ) := Nat.shiftLeft 9223372036854775808 (Nat.mul 64 i)
def pending (w : Bool) (v : ℕ) := Nat.sub (hi (count w)) (Nat.land v (hi (count w)))

def seek (w : Bool) (g : Weight) (x y z : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun v => allHigh w v)
    (fun _ prev v => allHigh w v || frcN (selected (pending w v)) fun i =>
       Tri.passes (patch w g x y z (pos w 0 i) (pos w 1 i) (pos w 2 i)) &&
       frcN (Nat.lor v (bit i)) prev)


def Mark (v i : ℕ) := v.testBit (64*i+63) = true

theorem high_bit (n i : ℕ) (h : i < n) : Mark (hi n) i :=
  have h₀ : slot 64 (hi n) i = 2^63 :=
    (congrArg (fun u => slot 64 u i) (high n)).trans
      (slot_packSum 64 n (fun _ => 2^63) (fun _ _ => by decide) i h)
  have h₁ := congrArg (fun x => x.testBit 63) h₀
  by simpa only [Mark,slot,show (mask 64).testBit 63 = true by decide +kernel,Nat.land_eq,Nat.mul_eq,Nat.shiftRight_eq,Nat.testBit_and,
      Nat.testBit_shiftRight,Nat.testBit_two_pow_self,Bool.and_true] using h₁

theorem all_ok {v : ℕ} {w : Bool} (h : allHigh w v = true) (i : ℕ) (hi : i < count w) :
    Mark v i :=
  have t := congrArg (fun x => x.testBit (64*i+63)) (Nat.beq_eq.mp h)
  have b := high_bit _ i hi
  by simpa only [Mark,Nat.land_eq,Nat.testBit_and,show (Batch.hi (count w)).testBit (64*i+63) = true from b,
       Bool.and_true] using t

theorem update (v i j : ℕ) (e : Mark (Nat.lor v (bit i)) j) : Mark v j ∨ i = j :=
  have h : bit i = 2^(64*i+63) := by
    rw [bit,Nat.shiftLeft_eq',Nat.shiftLeft_eq,pow_add,mul_comm,Nat.mul_eq,
       show (9223372036854775808:ℕ) = 2^63 by decide]
  by
    simp only [Mark,h,Nat.lor_eq,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq] at e
    exact e.imp id (fun h => by omega)

theorem clear_one {v i : ℕ} (h : Mark v i) : Sparse.clear v i 1 = true :=
  have m : hi 1 = 2^63 := by decide +kernel
  Nat.beq_eq.mpr <| Nat.eq_of_testBit_eq fun j =>
    if e : 63 = j then by
      simpa only [Mark,←e,m,Nat.land_eq,Nat.testBit_and,Nat.testBit_two_pow_self,
        Nat.shiftRight_eq,Nat.testBit_shiftRight,Nat.mul_eq,Bool.and_true] using h
    else by simp only [m,Nat.land_eq,Nat.testBit_and,Nat.testBit_two_pow_of_ne e,Bool.and_false]

theorem clear_zero (v i : ℕ) : Sparse.clear v i 0 = true :=
  have m : hi 0 = 0 := by decide +kernel
  by simp [Sparse.clear,m]

variable {w : Bool} {g : Weight} {x y z v : ℕ}

def Settled (w : Bool) (g : Weight) (x y z v : ℕ) :=
  ∀ i < count w, Mark v i ∨
    Tri.passes (patch w g x y z (pos w 0 i) (pos w 1 i) (pos w 2 i)) = true

theorem settle {v : ℕ} (t : ℕ) (h : seek w g x y z t v = true) : Settled w g x y z v :=
  match t with
  | 0 => fun i b => .inl (all_ok (w:=w) (v:=v) h i b)
  | n+1 =>
    have u := Bool.or_eq_true _ _ |>.mp (show (allHigh w v || frcN (selected (pending w v))
      (fun i => Tri.passes (patch w g x y z (pos w 0 i) (pos w 1 i) (pos w 2 i)) &&
        frcN (Nat.lor v (bit i)) (seek w g x y z n))) = true from h)
    u.elim (fun e i b => .inl (all_ok e i b)) fun e =>
      let i := selected (pending w v)
      have chk : Tri.passes (patch w g x y z (pos w 0 i) (pos w 1 i) (pos w 2 i)) = true ∧
          seek w g x y z n (Nat.lor v (bit i)) = true :=
        by simpa only [Jet.force_eq,Bool.and_eq_true] using e
      fun j b => ((settle n chk.2) j b).elim
        (fun mark => (update v i j mark).elim Or.inl (fun eq => .inr (eq ▸ chk.1)))
        Or.inr

theorem cover (h : Settled w g x y z v) (t lo n : ℕ)
    (enough : n ≤ 2^t) (endAt : lo+n ≤ count w) :
    Focus.seek w g x y z v t lo n = true :=
  match t with
  | 0 =>
    (Bool.or_eq_true _ _).mpr <| if e : n = 0 then
      .inl (e.symm ▸ clear_zero v lo)
    else
      have r : n = 1 := by omega
      have b : lo < count w := by omega
      (h lo b).imp (fun he => r.symm ▸ clear_one he) id
  | t+1 =>
    have bound : n ≤ 2^t*2 := by simpa only [pow_succ] using enough
    (Bool.or_eq_true _ _).mpr <| .inr <| Bool.and_eq_true_iff.mpr
      ⟨cover h t lo (n/2) (by omega) (by omega),
       cover h t (lo+n/2) (n-n/2) (by omega) (by omega)⟩

theorem restore {fuel : ℕ} (h : seek w g x y z fuel v = true) :
    Focus.seek w g x y z v 10 0 (count w) = true :=
  cover (settle fuel h) 10 0 (count w) (by cases w <;> decide) (Nat.zero_add _).le

def Imp (x y : Bool) := x = true → y = true

theorem any {a b c : Bool} (h : Imp b c) : Imp (a || b) (a || c) :=
  fun e => (Bool.or_eq_true _ _).mpr (((Bool.or_eq_true _ _).mp e).imp id h)

theorem both {a b c d : Bool} (h : Imp a c) (k : Imp b d) : Imp (a && b) (c && d) :=
  fun e => let ⟨l,r⟩ := Bool.and_eq_true_iff.mp e
           Bool.and_eq_true_iff.mpr ⟨h l,k r⟩

theorem force {a : ℕ} {f k : ℕ → Bool} (h : ∀ i, Imp (f i) (k i)) :
    Imp (frcN a f) (frcN a k) :=
  by simpa only [Jet.force_eq] using h a

theorem identity (a : Bool) : Imp a a := fun e => e

end T22.Price.Chart.Batch.JetPick
#print axioms T22.Price.Chart.Batch.JetPick.restore
