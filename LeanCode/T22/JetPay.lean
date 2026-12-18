import T22.JetGrid

/-! Evaluate the two endpoint tallies for a nonedge using the same
eight-bit neighbor columns as the degree and intersection checks. -/
noncomputable section
namespace T22.Price.Chart.Forest.JetPay
open CAP CAP.Enum Rank Rank.Labels Replay Finset
open Nonedge (Input)
open T22.Packed.Fast (force)
open Direct.Fast (count encode)
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
set_option Elab.async false

def bits (f : Outer.Map) (i : Label) (k : ℕ) := (f (vertex k) i).toNat

def column (f : Outer.Map) (i : Label) := encode (bits f i) 22
def both (q : ℕ) (i j : Label) := Nat.land (Quick.neighbors q i) (Quick.neighbors q j)
def tally (q : ℕ) (f : Outer.Map) (i j : Label) :=
  count (Nat.land (both q i j) (Nat.lor (column f i) (column f j)))

def outer (q : ℕ) (L : Limits) (n : Input) (M : Cal.Batch.Weights) (i j : Label) : Bool :=
  let c := count (both q i j)
  frcN (tally q L.required i j) fun a =>
  frcN (tally q L.allowed i j) fun b =>
  allBelow (fun h =>
    if Nat.ble a h && Nat.ble h b then Outer.row L n M i j ⟨false,c,h,false⟩ else true) (c+1)

def pair (q : ℕ) (L : Limits) (n : Input) (i j : Label) :=
  if edge q i j then Input.frame q n i j else outer q L n (matrix n.base) i j

def valid (q : ℕ) (L : Limits) (n : Input) : Bool :=
  Nat.blt q (Nat.shiftLeft 1 234) &&
  Nat.beq (Input.route q n n.na) n.A && Nat.beq (Input.route q n n.nb) n.B &&
  allPairs (fun i j => !(Nat.blt i.val j.val) || pair q L n i j)

open Stripe
def balance (q : ℕ) (L : Limits) (data : ℕ) (p : Payload) (v z d : ℕ) :=
  let F := Stars.gate L (vertex v) (RefStars.row z d) d
  let pos := Nat.add (RefStars.pre p.A d) (RefStars.cost q data p.arcs p.losses p.C v z d)
  frcN F fun f => Nat.beq (Nat.land (Nat.sub pos (RefStars.negative p.stars p.B v d)) f) f

def stars (q : ℕ) (L : Limits) (p : Payload) (data : ℕ) :=
  Stripe.valid p && allBelow (fun v => frcN (slot 64 data v) fun z => frcN (slot 5 z 10) fun d =>
    RefStars.verify q v z d && balance q L data p v z d) 22

def main (q : ℕ) (L : Limits) (d : Detail) (address : ℕ) :=
  symmetricTest L && valid q L d.input &&
    stars q L d.input.base address &&
    decide (18528753615*2^56 < 100000000*d.amount)

theorem bound (b : Bool) : b.toNat < 2 := by decide +revert

theorem or_slot (x y i : ℕ) :
    slot 8 (Nat.lor x y) i = slot 8 x i ||| slot 8 y i := by
  simp only [slot,Nat.lor_eq,Nat.land_eq,Nat.shiftRight_eq,Nat.shiftRight_or_distrib,
    Nat.and_or_distrib_right]

theorem or_bool (a b : Bool) : a.toNat ||| b.toNat = (a || b).toNat := by decide +revert
theorem and_bool (a b : Bool) : a.toNat &&& b.toNat = (a && b).toNat := by decide +revert

theorem either (f : Outer.Map) (i j : Label) :
    Nat.lor (column f i) (column f j) =
      packSum 8 22 (fun k => (f (vertex k) i || f (vertex k) j).toNat) :=
  have ht (t : Label) (k : ℕ) (_ : k < 22) : bits f t k < 2^8 := (bound _).trans (by decide)
  have hc (t : Label) : column f t < 2^(8*22) :=
    (Direct.Fast.encode_eq (bits f t) 22).trans_lt (packSum_lt 8 22 _ (ht t))
  (packSum_slot 8 22 _ (Nat.or_lt_two_pow (hc i) (hc j))).symm.trans <|
    packSum_congr 8 22 fun k hk =>
      (or_slot _ _ _).trans <|
        (congrArg₂ (· ||| ·)
          ((congrArg (fun n => slot 8 n k) (Direct.Fast.encode_eq (bits f i) 22)).trans
            (slot_packSum 8 22 _ (ht i) k hk))
          ((congrArg (fun n => slot 8 n k) (Direct.Fast.encode_eq (bits f j) 22)).trans
            (slot_packSum 8 22 _ (ht j) k hk))).trans (or_bool _ _)

theorem mask_eq {q : ℕ} (h : q < 2^234) (i j : Label) :
    both q i j = packSum 8 22 (fun k => (edge q (vertex k) i && edge q (vertex k) j).toNat) :=
  have b (t : Label) (k : ℕ) (_ : k < 22) : Direct.Fast.bits q t k < 2^8 :=
    (Direct.Fast.small _ _ _).trans (by decide)
  by
    simp only [both,Quick.neighbors,Direct.Wide.neigh_eq h,Direct.Fast.nbr,Direct.Fast.encode_eq,
      Nat.land_eq,packSum_and 8 22 _ _ (b i) (b j),Direct.Fast.bits,and_bool]
    exact packSum_congr 8 22 fun k _ => congrArg Bool.toNat
      (congrArg₂ (· && ·) (Rank.edge_swap q i (vertex k)) (Rank.edge_swap q j (vertex k)))

theorem tally_eq {q : ℕ} (h : q < 2^234) (f : Outer.Map) (i j : Label) :
    tally q f i j = Outer.tally q f i j :=
  have b₁ (k : ℕ) (_ : k < 22) :
      (edge q (vertex k) i && edge q (vertex k) j).toNat < 2^8 := (bound _).trans (by decide)
  have b₂ (k : ℕ) (_ : k < 22) :
      (f (vertex k) i || f (vertex k) j).toNat < 2^8 := (bound _).trans (by decide)
  by
    simp only [tally,mask_eq h,either,Nat.land_eq,packSum_and 8 22 _ _ b₁ b₂,and_bool,Outer.sum_tally]
    exact (Direct.Fast.count_eq (fun k => (Outer.touches q f i j (vertex k)).toNat)
      (fun _ => bound _)).trans (sum_congr rfl fun k _ =>
        congrArg (fun v => (Outer.touches q f i j v).toNat)
          (show vertex k.val = k from Fin.ext (Nat.mod_eq_of_lt k.isLt)))

theorem valid_eq {q : ℕ} (h : q < 2^234) (L : Limits) (n : Input) :
    valid q L n = Outer.valid q L n := by
  simp only [valid,Outer.valid,pair,Outer.pair,outer,Outer.outer,tally_eq h,both]

theorem balance_eq {q data : ℕ} (L : Limits) (p : Payload) (v : Label) (z d : ℕ)
    (hd : ∀ a : Label, RefStars.deg data a.val = Speed.degree q a)
    (hr : Matches q v (RefStars.row z d)) :
    balance q L data p v.val z d =
      Stars.accepts L v (RefStars.row z d) (Speed.setup q p v (RefStars.row z d)) :=
  let t := Speed.setup q p v (RefStars.row z d)
  have he : Nat.add (RefStars.pre p.A d) (RefStars.arcs t + RefStars.pairs t) = batchPos t :=
    (Nat.add_assoc _ _ _).symm
  have x : Nat.add (RefStars.pre p.A d)
      (RefStars.cost q data p.arcs p.losses p.C v.val z d) = batchPos t :=
    (congrArg (Nat.add (RefStars.pre p.A d)) (RefStars.cost_eq p v _ _ hd hr)).trans he
  by
    simp only [balance,x,show vertex v.val = v from Fin.ext (Nat.mod_eq_of_lt v.isLt)]
    rfl

theorem stars_ok {q : ℕ} {p : Payload} {addr : ℕ} {L : Limits} (hq : q < 2^234)
    (h : stars q L p addr = true) : Stars.validate q L p addr = true :=
  let z := fun i => slot 64 addr i
  let d := fun i => slot 5 (z i) 10
  let ⟨hp,hv⟩ := Bool.and_eq_true_iff.mp h
  have ok (v : Label) : Speed.verify q v (RefStars.row (z v.val) (d v.val)) = true ∧
      balance q L addr p v.val (z v.val) (d v.val) = true :=
    have hh := (allBelow_iff _ _).mp hv v.val v.isLt
    by simpa only [force,RefStars.verify_eq hq v,Bool.and_eq_true] using hh
  have hd : ∀ a : Label, RefStars.deg addr a.val = Speed.degree q a := fun a =>
    (RefStars.degree_at addr a.val).trans
      (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ok a).1).1).2)
  Bool.and_eq_true_iff.mpr ⟨hp,(allBelow_iff _ _).mpr fun i _ =>
    let v := vertex i
    have hh := ok v
    have he := balance_eq L p v _ _ hd (Speed.verify_ok hq hh.1)
    by simpa only [force,Stars.check,RefStars.row,Bool.and_eq_true] using
      And.intro hh.1 (he.symm.trans hh.2)⟩

theorem receipt {q a : ℕ} {L : Limits} {d : Detail} (h : main q L d a = true) :
    paid q L d a = true :=
  let ⟨u,c⟩ := Bool.and_eq_true_iff.mp h
  let ⟨v,s⟩ := Bool.and_eq_true_iff.mp u
  let ⟨t,x⟩ := Bool.and_eq_true_iff.mp v
  have hq := (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp x).1).1).1).trans_eq (Nat.one_shiftLeft _)
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨t,(valid_eq hq L d.input).symm.trans x⟩,stars_ok hq s⟩,c⟩

end T22.Price.Chart.Forest.JetPay
#print axioms T22.Price.Chart.Forest.JetPay.receipt
