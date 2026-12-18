import T22.PriceSpeed

/-! A single packed neighbor mask authenticates a row's degree and all
its listed labels. Once every degree passes, neighbor degrees can be
read from those same rows. The inner loop visits unordered pairs in
known increasing order and adds both the arc and the loss charges. -/

noncomputable section
namespace T22.Price.RefStars
open CAP CAP.Enum Rank Rank.Labels Replay Stripe
open T22.Packed.Fast (addUp addUp_eq force)

def idx (z i : ℕ) := Nat.mod (slot 5 z i) 22
def sel (b : Bool) (u : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 0 u b

def deg (data a : ℕ) := Nat.land (Nat.shiftRight data (Nat.add 50 (Nat.mul 64 a))) 31
def connect (q a b : ℕ) := Nat.beq (Nat.land 1 (Nat.shiftRight q
    (Nat.sub 233 (Nat.add a (Nat.div (Nat.mul b (Nat.sub b 1)) 2))))) 1
def px (m a b : ℕ) := Nat.land (Nat.shiftRight m (Nat.mul 28 (Nat.add (Nat.mul 22 a) b))) 268435455

def scalar' (d x : ℕ) := Nat.mul x (ones 52 (Nat.shiftLeft 1 d))
def pre (A d : ℕ) :=
  Nat.add (Nat.add (scalar' d (Nat.add BIAS 549755813888)) (Nat.mul A (ext d)))
    (Nat.shiftLeft (bad d) 41)
def negative (s B v d : ℕ) :=
  finishNeg (scalar' d (slot 40 s v)) B (addUp d (flags d))
    (addUp d fun i => addUp i fun j => eitherWord d i j)

def cost (q data arcs losses C v z d : ℕ) : ℕ :=
  addUp d fun i => frcN (idx z i) fun a =>
    Nat.add (Nat.mul (Nat.add (Nat.add (px arcs v a) C)
      (sel (Nat.beq (deg data a) 4) PEN)) (flags d i))
      (addUp i fun j =>
        let b := idx z j
        Nat.add (Nat.mul (px losses b a) (eitherWord d i j))
          (sel (connect q b a) (Nat.shiftLeft (bothWord d i j) 41)))

def balance (q data arcs losses s A B C v z d : ℕ) :=
  let F := scalar' d BIAS
  let pos := Nat.add (pre A d) (cost q data arcs losses C v z d)
  Nat.beq (Nat.land (Nat.sub pos (negative s B v d)) F) F


def verify (q v z d : ℕ) :=
  frcN (Direct.Wide.neigh q v) fun near =>
    Nat.ble d 10 && Nat.beq d (Direct.Fast.count near) &&
    allBelow (fun j => Nat.beq (slot 8 near (idx z j)) 1 &&
      (Nat.beq j 0 || Nat.blt (idx z (Nat.sub j 1)) (idx z j))) d
def stars (q : ℕ) (p : Payload) (data : ℕ) :=
  Stripe.valid p && allBelow (fun v => frcN (slot 64 data v) fun z => frcN (slot 5 z 10) fun d =>
    verify q v z d && balance q data p.arcs p.losses p.stars p.A p.B p.C v z d) 22

open Finset

def row (z d : ℕ) : Row := ⟨d,fun j => vertex (slot 5 z j)⟩
theorem neighbor_bit {q : ℕ} (hq : q < 2^234) (v a : Label) :
    Nat.beq (slot 8 (Direct.Wide.neigh q v.val) a.val) 1 = edge q v a := by
  rw [Direct.Wide.neigh_eq hq,Direct.Fast.nbr,Direct.Fast.encode_eq]
  have b : ∀ i < 22, Direct.Fast.bits q v i < 2^8 :=
    fun i _ => (Direct.Fast.small _ _ _).trans (by decide)
  rw [slot_packSum 8 22 _ b a.val a.isLt,Direct.Fast.bits,
      show vertex a.val = a by exact Fin.ext (Nat.mod_eq_of_lt a.isLt)]
  cases edge q v a <;> rfl

theorem verify_eq {q : ℕ} (hq : q < 2^234) (v : Label) (z d : ℕ) :
    verify q v.val z d = Speed.verify q v (row z d) := by
  rw [verify,force,Speed.verify]
  refine congrArg (fun a => Nat.ble d 10 && Nat.beq d (Speed.degree q v) && a)
    (congrArg (fun f => allBelow f d) (funext ?_))
  intro j
  exact congrArg (· && (Nat.beq j 0 || Nat.blt (idx z (Nat.sub j 1)) (idx z j)))
    (neighbor_bit hq v ((row z d).atIndex j))

theorem degree_at (data a : ℕ) : deg data a = slot 5 (slot 64 data a) 10 := by
  have h₁ : (50+64*a) = (64*a+50) := Nat.add_comm _ _
  change (data >>> (50+64*a)) &&& 31 = ((data >>> (64*a)) &&& (2^64-1)) >>> 50 &&& 31
  rw [h₁,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow ((data >>> (64*a)) &&& (2^64-1)),Nat.and_div_two_pow,Nat.and_assoc,Nat.shiftRight_eq_div_pow (data >>> (64*a))]
  rfl

theorem sel_eq (b : Bool) (x : ℕ) : sel b x = if b then x else 0 := by cases b <;> rfl

theorem penalty_eq {q : ℕ} {a b : Label} (h : b < a) (x : ℕ) :
    sel (connect q b.val a.val) (Nat.shiftLeft x 41) =
      Nat.mul (if edge q a b then PEN else 0) x := by
  have hv : edge q a b = connect q b.val a.val := by
    rw [edge,if_neg (fun e => (Nat.blt_eq.mp e).asymm h),Nat.blt_eq.mpr h,Bool.true_and]
    rfl
  rw [hv, sel_eq,Nat.mul_eq]
  split
  · exact (Nat.shiftLeft_eq x 41).trans (Nat.mul_comm x _)
  · simp

def arcs (t : Test) := addUp t.d (fun i => Nat.mul (premium t i) (flags t.d i))
def pairs (t : Test) := addUp t.d fun i => addUp i fun j => Nat.add
    (Nat.mul (t.q i j) (eitherWord t.d i j))
    (Nat.mul (repeatCost t i j) (bothWord t.d i j))

theorem cost_eq {q data : ℕ} (p : Payload) (v : Label) (z d : ℕ)
    (hd : ∀ a : Label, deg data a.val = Speed.degree q a)
    (hr : Matches q v (row z d)) :
    let t := Speed.setup q p v (row z d)
    cost q data p.arcs p.losses p.C v.val z d = arcs t + pairs t := by
  simp only [cost,force,Nat.add_eq,arcs,pairs,addUp_eq]
  rw [sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i hi => ?_)
  · rw [sel_eq]
    have e : deg data (idx z i) = Speed.degree q ((row z d).atIndex i) := hd ((row z d).atIndex i)
    rw [e]
    rfl
  · refine sum_congr rfl fun j hj => ?_
    have he := hr.sorted j i (mem_range.mp hj) (mem_range.mp hi)
    exact congrArg (fun x => Nat.mul (px p.losses (idx z j) (idx z i)) (eitherWord d i j) + x)
      (penalty_eq (q:=q) he (bothWord d i j))

theorem balance_eq {q data : ℕ} (p : Payload) (v : Label) (z d : ℕ)
    (hd : ∀ a : Label, deg data a.val = Speed.degree q a)
    (hr : Matches q v (row z d)) :
    balance q data p.arcs p.losses p.stars p.A p.B p.C v.val z d =
      Stripe.test (Speed.setup q p v (row z d)) := by
  let t := Speed.setup q p v (row z d)
  have he : Nat.add (pre p.A d) (arcs t + pairs t) = batchPos t :=
    (Nat.add_assoc _ _ _).symm
  have x : Nat.add (pre p.A d) (cost q data p.arcs p.losses p.C v.val z d) = batchPos t :=
    (congrArg (Nat.add (pre p.A d)) (cost_eq p v z d hd hr)).trans he
  exact congrArg (fun n => Nat.beq (Nat.land (Nat.sub n (negative p.stars p.B v.val d))
    (scalar' d BIAS)) (scalar' d BIAS)) x

theorem sound {q : ℕ} {p : Payload} {addr : ℕ} (hq : q < 2^234)
    (h : stars q p addr = true) : Speed.stars q p addr = true := by
  let z := fun i => slot 64 addr i
  let d := fun i => slot 5 (z i) 10
  obtain ⟨hp,hv⟩ := Bool.and_eq_true_iff.mp h
  have ok (v : Label) : Speed.verify q v (row (z v.val) (d v.val)) = true ∧
      balance q addr p.arcs p.losses p.stars p.A p.B p.C v.val (z v.val) (d v.val) = true := by
    have h := (allBelow_iff _ _).mp hv v.val v.isLt
    rw [force,force,verify_eq hq v] at h
    exact Bool.and_eq_true_iff.mp h
  have hd : ∀ a : Label, deg addr a.val = Speed.degree q a := fun a => by
    rw [degree_at]
    exact Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ok a).1).1).2
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hp,(allBelow_iff _ _).mpr ?_⟩
  intro i _hi
  let v := vertex i
  have hh := ok v
  have he := balance_eq p v _ _ hd (Speed.verify_ok hq hh.1)
  simp only [force,Speed.test]
  exact Bool.and_eq_true_iff.mpr ⟨hh.1,he.symm.trans hh.2⟩

end T22.Price.RefStars
