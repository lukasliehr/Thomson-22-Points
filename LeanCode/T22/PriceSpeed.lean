import T22.PriceRun

/-! Force the neighborhood code and each unmapped index once before
evaluating the entire local comparison. -/
noncomputable section
namespace T22.Price.Speed
open CAP CAP.Enum Rank Rank.Labels Replay
open Stripe (Row)

def degree (q : ℕ) (i : Label) := Direct.Fast.count (Direct.Wide.neigh q i)

def verify (q : ℕ) (v : Label) (r : Row) : Bool :=
  Nat.ble r.d 10 && Nat.beq r.d (degree q v) &&
  allBelow (fun j => edge q v (r.atIndex j) &&
    (Nat.beq j 0 || Nat.blt (r.atIndex (j-1)).val (r.atIndex j).val)) r.d

theorem degree_eq {q : ℕ} (h : q < 2^234) (i : Label) : degree q i = Rank.degree q i :=
  by rw [degree,Direct.Wide.neigh_eq h,Direct.Fast.deg_eq]

theorem ordered {r : Row} (step : ∀ j : ℕ, j+1 < r.d → r.atIndex j < r.atIndex (j+1)) (i : ℕ) :
    ∀ j, i < j → j < r.d → r.atIndex i < r.atIndex j
  | 0, w, _ => False.elim ((Nat.not_lt_zero i) w)
  | j+1, w, z => (Nat.lt_succ_iff_lt_or_eq.mp w).elim
      (fun l => lt_trans (ordered step i j l (Nat.lt_of_succ_lt z)) (step j z))
      (fun eq => eq.symm ▸ step j z)

theorem verify_ok {q : ℕ} {r : Row} {v : Label} (h : q < 2^234)
    (e : verify q v r = true) : Stripe.Matches q v r :=
  let ⟨a,f⟩ := Bool.and_eq_true_iff.mp e
  let ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
  have step (j : ℕ) (hj : j+1 < r.d) : r.atIndex j < r.atIndex (j+1) :=
    have hh := (Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp f (j+1) hj)).2
    Nat.blt_eq.mp (((Bool.or_eq_true _ _).mp hh).resolve_left (fun eq => Nat.succ_ne_zero j (Nat.beq_eq.mp eq)))
  ⟨Nat.ble_eq.mp b,(Nat.beq_eq.mp c).trans (degree_eq h v), ordered step,
    fun j hj => (Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp f j hj)).1⟩

def setup (q : ℕ) (p : Payload) (v : Label) (r : Row) : Stripe.Test :=
  ⟨r.d,slot 40 p.stars v.val,p.A,p.B,p.C,
   fun i => slot 28 p.arcs (ij v (r.atIndex i)),
   fun i j => slot 28 p.losses (ij (r.atIndex j) (r.atIndex i)),
   fun i => Nat.beq (degree q (r.atIndex i)) 4,
   fun i j => edge q (r.atIndex i) (r.atIndex j)⟩

def test (q : ℕ) (p : Payload) (v : Label) (z : ℕ) :=
  frcN (slot 5 z 10) fun d =>
    let r : Row := ⟨d,fun i => vertex (slot 5 z i)⟩
    verify q v r && Stripe.test (setup q p v r)

def stars (q : ℕ) (p : Payload) (data : ℕ) :=
  Stripe.valid p && allV fun v => frcN (slot 64 data v.val) (test q p v)

theorem ok {q : ℕ} {p : Payload} {addr : ℕ} (h : q < 2^234)
    (hh : stars q p addr = true) (v : Label) (s : Finset Label)
    (hs : Star.allowed q v s) : (record p).minStar v ≤ (record p).localCost q v s :=
  let ⟨hp,ha⟩ := Bool.and_eq_true_iff.mp hh
  have hb := allV_sound ha v
  let r := Stripe.unpack addr v
  have e : verify q v r = true ∧ Stripe.test (Stripe.setup q p v r) = true :=
    by simpa only [Packed.Fast.force,test,setup,degree_eq h,Stripe.setup,Stripe.unpack,r,Bool.and_eq_true] using hb
  have m := verify_ok h e.1
  have hn := Stripe.passed _ (Stripe.small m hp) e.2 _ (Stripe.mask_lt _ s)
  sub_nonneg.mp ((sub_nonneg.mpr (Int.ofNat_le.mpr hn)).trans_eq (Stripe.net p m hs))

end T22.Price.Speed
