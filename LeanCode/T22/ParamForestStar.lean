import T22.ParamForest
import T22.PriceSpeed

/-! Restrict the 52-bit star stripes to sets satisfying the forced and
forbidden spokes. Each possible marking retains its slot's guard bit. -/
noncomputable section
namespace T22.Price.Chart.Forest.Stars
open CAP CAP.Enum Finset Rank Rank.Labels Replay Stripe
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

def marks (d : ℕ) := Nat.mul BIAS (ones 52 (Nat.shiftLeft 1 d))

def spokes (L : Limits) (v : Label) (r : Row) (i : ℕ) : ℕ :=
  let f := Nat.mul BIAS (flags r.d i)
  if L.required v (r.atIndex i) then f
  else if L.allowed v (r.atIndex i) then marks r.d else Nat.sub (marks r.d) f

def gate (L : Limits) (v : Label) (r : Row) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (marks r.d) (fun i x => Nat.land x (spokes L v r i))

def accepts (L : Limits) (v : Label) (r : Row) (t : Test) :=
  frcN (gate L v r r.d) (fun x => Nat.beq (Nat.land (Nat.sub (batchPos t) (batchNeg t)) x) x)

def check (q : ℕ) (L : Limits) (p : Payload) (v : Label) (z : ℕ) :=
  frcN (slot 5 z 10) fun d =>
    let r : Row := ⟨d,fun i => vertex (slot 5 z i)⟩
    Speed.verify q v r && accepts L v r (Speed.setup q p v r)

def validate (q : ℕ) (L : Limits) (p : Payload) (address : ℕ) :=
  Stripe.valid p && allV fun v => frcN (slot 64 address v.val) (check q L p v)

theorem land_slot (x y i : ℕ) :
    slot 52 (Nat.land x y) i = slot 52 x i &&& slot 52 y i := by
  simp only [slot,Nat.land_eq,Nat.shiftRight_eq,Nat.shiftRight_and_distrib,Nat.and_assoc]
  rw [← Nat.and_assoc (mask 52),Nat.and_comm (mask 52),Nat.and_assoc,Nat.and_self]

theorem marks_eq (d : ℕ) : marks d = packSum 52 (2^d) (fun _ => BIAS) := by
  rw [marks,Nat.mul_eq,Nat.shiftLeft_eq',Nat.one_shiftLeft,ones_eq _ _ (by decide),packSum_const 52 (2^d) BIAS]

theorem flags_eq' {d i : ℕ} (hd : d ≤ 10) (hi : i < d) :
    Nat.mul BIAS (flags d i) = packSum 52 (2^d) (fun j => BIAS * bit j i) := by
  rw [Nat.mul_eq,packSum_mul,flag_eq hd hi]

variable {q : ℕ} {L : Limits} {D : Cell} {W : Star.Marking} {v : Label} {r : Row}

theorem retained (hc : L.covers q D) (hw : D.PossibleIn q W)
    (hd : r.d ≤ 10) (i : ℕ) (hi : i < r.d) :
    slot 52 (spokes L v r i) (maskOf r (W v)) = BIAS := by
  have ht := mask_lt r (W v)
  have he (t : ℕ) : BIAS*bit t i ≤ BIAS :=
    by unfold bit; cases t.testBit i <;> simp
  have hb : BIAS < 2^52 := by decide
  have hm : bit (maskOf r (W v)) i = (mark W v (r.atIndex i)).toNat := by
    rw [bit,marked_eq hi]; rfl
  unfold spokes
  split
  next h =>
    rw [flags_eq' hd hi,slot_packSum _ _ _ (fun k _ => (he k).trans_lt hb) _ ht,
      hm,(hc _ hw).1 _ _ h]
    exact mul_one _
  split
  · rw [marks_eq,slot_packSum _ _ _ (fun _ _ => hb) _ ht]
  next h =>
    have hn : mark W v (r.atIndex i) = false :=
      Bool.eq_false_iff.mpr (fun e => h ((hc _ hw).2.1 _ _ e))
    rw [Nat.sub_eq,marks_eq,flags_eq' hd hi,packSum_sub _ _ _ _ (fun k _ => he k),
      slot_packSum _ _ _ (fun k _ => lt_of_le_of_lt (Nat.sub_le _ _) hb) _ ht,hm,hn]
    simp

theorem keep (hc : L.covers q D) (hw : D.PossibleIn q W) (hd : r.d ≤ 10)
    (n : ℕ) (hn : n ≤ r.d) :
    slot 52 (gate L v r n) (maskOf r (W v)) = BIAS := by
  induction n with
  | zero =>
    change slot 52 (marks r.d) _ = _
    rw [marks_eq,slot_packSum _ _ _ (fun _ _ => (by decide : BIAS < 2^52)) _ (mask_lt _ _)]
  | succ n ih =>
    change slot 52 (Nat.land (gate L v r n) (spokes L v r n)) _ = _
    rw [land_slot,ih (Nat.le_of_succ_le hn),retained hc hw hd n hn,Nat.and_self]

theorem restricted (hc : L.covers q D) (hw : D.PossibleIn q W)
    (t : Test) (hd : t.d = r.d) (hs : Small t) (h : accepts L v r t = true) :
    BIAS + neg t (maskOf r (W v)) ≤ pos t (maskOf r (W v)) := by
  have bound (k : ℕ) : neg t k ≤ pos t k :=
    (neg_lt t hs k).le.trans ((by decide : 2^41 ≤ BIAS).trans (pos_ge t k))
  have hraw : Nat.land (batchPos t - batchNeg t) (gate L v r r.d) = gate L v r r.d := by
    rw [accepts,Packed.Fast.force] at h
    exact Nat.eq_of_beq_eq_true h
  have ht := mask_lt r (W v)
  have e := congrArg (fun x => slot 52 x (maskOf r (W v))) hraw
  simp only [land_slot,keep hc hw (hd ▸ hs.degree) r.d le_rfl] at e
  rw [←forward t hs,←backward t hs,packSum_sub _ _ _ _ (fun k _ => bound k),
    slot_packSum _ _ _ (fun k _ => (Nat.sub_le _ _).trans_lt (pos_lt t hs k)) _
      (by rw [hd];exact ht)] at e
  have hh : BIAS ≤ pos t (maskOf r (W v)) - neg t (maskOf r (W v)) :=
    e.symm.le.trans Nat.and_le_left
  have hb := bound (maskOf r (W v))
  omega

theorem star_check {p : Payload} {address : ℕ} (hg : q < 2^234)
    (hc : L.covers q D) (h : validate q L p address = true)
    (W : Star.Marking) (hw : D.PossibleIn q W) (v : Label) :
    (record p).sheet.starLo v ≤ star q (record p).sheet.prices v (W v) :=
  let ⟨hp,ha⟩ := Bool.and_eq_true_iff.mp h
  have hb := allV_sound ha v
  let r := Stripe.unpack address v
  have e : Speed.verify q v r = true ∧ accepts L v r (Stripe.setup q p v r) = true :=
    by simpa only [Packed.Fast.force,check,Speed.setup,Speed.degree_eq hg,Stripe.setup,Stripe.unpack,r,
      Bool.and_eq_true] using hb
  have m := Speed.verify_ok hg e.1
  have hn := restricted hc hw _ rfl (Stripe.small m hp) e.2
  have hl := sub_nonneg.mp ((sub_nonneg.mpr (Int.ofNat_le.mpr hn)).trans_eq
      (Stripe.net p m (hw.1.localChoice v)))
  (div_le_div_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr hl)
      (show (0:ℝ) ≤ 2^30 by norm_num)).trans_eq (star_scaled _ _ _ _).symm

end T22.Price.Chart.Forest.Stars
#print axioms T22.Price.Chart.Forest.Stars.star_check
