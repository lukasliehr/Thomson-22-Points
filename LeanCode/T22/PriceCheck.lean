import T22.PricePairSum

noncomputable section
namespace T22.Price.Stripe
open CAP CAP.Enum Finset Rank Rank.Labels Replay

def setup (q : ℕ) (p : Payload) (v : Label) (r : Row) : Test :=
  ⟨r.d,slot 40 p.stars v.val,p.A,p.B,p.C,
   fun i => slot 28 p.arcs (ij v (r.atIndex i)),
   fun i j => slot 28 p.losses (ij (r.atIndex j) (r.atIndex i)),
   fun i => Nat.beq (degree q (r.atIndex i)) 4,
   fun i j => edge q (r.atIndex i) (r.atIndex j)⟩

def valid (p : Payload) :=
  Nat.blt p.A (2^28) && Nat.blt p.B (2^28) && Nat.blt p.C (2^28)

variable {q : ℕ} {v : Label} {r : Row} {s : Finset Label} {p : Payload}

theorem small (m : Matches q v r) (h : valid p = true) : Small (setup q p v r) :=
  let ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  let ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  ⟨m.size,slot_lt _ _ _,Nat.blt_eq.mp c,Nat.blt_eq.mp d,Nat.blt_eq.mp b,fun _ => slot_lt _ _ _,
   fun _ _ => slot_lt _ _ _⟩

theorem arc_single (p : Payload) (h : Star.allowed q v s) {i : ℕ} (hi : i < r.d) :
    ((premium (setup q p v r) i * bit (maskOf r s) i : ℕ):ℤ) =
      ((record p).arc v (r.atIndex i) + (2^27+p.C)) * (bit (maskOf r s) i:ℤ) :=
  if e : r.atIndex i ∈ s then
    have hn := h.2.1 _ e
    by simp only [premium,setup,Nat.beq_eq,if_neg hn,add_zero,record,Nat.cast_mul,Nat.cast_add]
       ring
  else by simp [bit,marked_eq hi,e]

theorem join_zero (p : Payload) (h : Star.allowed q v s) {i j : ℕ} (hi : i < r.d) (hj : j < i) :
    repeatCost (setup q p v r) i j * mixed (maskOf r s) i j = 0 :=
  if e : r.atIndex i ∈ s then
    if f : r.atIndex j ∈ s then
      have hn := h.2.2.2.2.2.2.2 _ e _ f
      by simp [repeatCost,setup,hn]
    else by simp [mixed,marked_eq (hj.trans hi),f]
  else by simp [mixed,marked_eq hi,e]

theorem pair_single (p : Payload) (h : Star.allowed q v s) {i j : ℕ} (hi : i < r.d) (hj : j < i) :
    let t := setup q p v r
    let k := maskOf r s
    ((t.q i j * either k i j + repeatCost t i j * mixed k i j:ℕ):ℤ) =
      (record p).loss (r.atIndex j) (r.atIndex i) * (either k i j:ℤ) +
      2^27 * (either k i j:ℤ) :=
  by
    simp only [join_zero p h hi hj,add_zero,Nat.cast_mul]
    simp only [record,setup]
    ring


theorem arc_total (p : Payload) (m : Matches q v r) (h : Star.allowed q v s) :
    ((∑ i ∈ range r.d, premium (setup q p v r) i * bit (maskOf r s) i : ℕ) : ℤ) =
      (∑ i ∈ s, (record p).arc v i) + (2^27 + p.C) * (s.card : ℤ) :=
  (Nat.cast_sum _ _).trans ((sum_congr rfl fun _ hi =>
    arc_single p h (mem_range.mp hi)).trans
      ((selected m h (fun i => (record p).arc v i + (2^27 + p.C))).trans
        (by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (s.card:ℤ),add_mul])))

theorem pair_accum (p : Payload) (m : Matches q v r) (h : Star.allowed q v s) :
    let t := setup q p v r
    let k := maskOf r s
    ((∑ i ∈ range r.d, ∑ j ∈ range i,
      (t.q i j * either k i j + repeatCost t i j * mixed k i j) : ℕ):ℤ) =
      (record p).sumLoss q v s + 2^27 * ((∑ i ∈ range r.d, ∑ j ∈ range i, either k i j:ℕ):ℤ) :=
  have e := sum_congr (s₁ := range r.d) rfl fun i hi =>
    sum_congr (s₁ := range i) rfl fun j hj => pair_single p h (mem_range.mp hi) (mem_range.mp hj)
  by
    simp only [Nat.cast_sum]
    simpa only [sum_add_distrib,← mul_sum,sum_loss (record p) s m] using e


theorem net (p : Payload) (m : Matches q v r) (h : Star.allowed q v s) :
    let t := setup q p v r
    let k := maskOf r s
    (pos t k : ℤ) - ((BIAS + neg t k:ℕ):ℤ) =
       (record p).localCost q v s - (record p).minStar v :=
  have ha := arc_total p m h
  have hp := pair_accum p m h
  have hh : ∑ i ∈ range r.d, bit (maskOf r s) i = s.card :=
    (Packed.Fast.addUp_eq _ _).symm.trans (hits_eq m h)
  have hd : (setup q p v r).d = r.d := rfl
  by
    dsimp only
    rw [pos, neg, hd, rejected m h, penalty m h,hh]
    simp only [Nat.cast_add,ha,hp]
    simp only [Record.localCost,setup,record,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,
      mul_zero,Nat.cast_zero]
    ring


def stars (q : ℕ) (p : Payload) (addr : ℕ) : Bool :=
  valid p && allV (fun v =>
    let r := unpack addr v
    verify q v r && test (setup q p v r))

theorem lower {addr : ℕ} (h : stars q p addr = true) (v : Label)
    (s : Finset Label) (hs : Star.allowed q v s) :
    (record p).minStar v ≤ (record p).localCost q v s :=
  let ⟨hv,ht⟩ := Bool.and_eq_true_iff.mp h
  let ⟨a,b⟩ := Bool.and_eq_true_iff.mp (allV_sound ht v)
  have m := verify_ok a
  have hb := passed _ (small m hv) b _ (mask_lt _ s)
  sub_nonneg.mp ((sub_nonneg.mpr (Int.ofNat_le.mpr hb)).trans_eq (net p m hs))

theorem supply {addr : ℕ} (hs : stars q p addr = true)
    (ht : checkTotal p = true) (hp : checkPairs q p = true) :
    ∃ w, Valid q w :=
  ⟨record p,⟨Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _⟩,
   fun i j hij z hz =>
     have hraw := ((Bool.or_eq_true _ _).mp (allPairs_sound hp i j)).resolve_left
        (fun f => Bool.false_ne_true (((Bool.not_eq_true' _).mp f).symm.trans (Nat.blt_eq.mpr hij)))
     have e := test_sound hraw z hz
     by simpa only [lane,get_eq] using e,
   lower hs,
   by simpa only [checkTotal,amount_eq,decide_eq_true_eq] using ht⟩

end T22.Price.Stripe
