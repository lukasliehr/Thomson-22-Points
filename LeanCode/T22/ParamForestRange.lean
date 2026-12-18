import T22.ParamForestClip

/-! The union of the two forced sets of spokes gives a lower bound
on lost common neighbors. The corresponding union of possible spokes
gives an upper bound. Each neighbor is counted at most once. -/
noncomputable section
namespace T22.Price.Chart.Forest.Outer
open Rank Rank.Labels CAP CAP.Enum Finset Replay
open Nonedge (Input)
open Rank.Star (Marking)
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

abbrev Map := Label → Label → Bool

def touches (q : ℕ) (f : Map) (i j k : Label) :=
  edge q k i && edge q k j && (f k i || f k j)

def tally (q : ℕ) (f : Map) (i j : Label) :=
  Packed.Fast.addUp 22 fun n => (touches q f i j (vertex n)).toNat

theorem sum_tally (q : ℕ) (f : Map) (i j : Label) :
    tally q f i j = ∑ k, (touches q f i j k).toNat := by
  rw [tally,Packed.Fast.addUp_eq,← Fin.sum_univ_eq_sum_range]
  simp [vertex,Nat.mod_eq_of_lt (Fin.isLt _)]

theorem monotone (q : ℕ) {f g : Map} (h : ∀ i j, f i j = true → g i j = true)
    (i j : Label) : tally q f i j ≤ tally q g i j := by
  rw [sum_tally,sum_tally]
  apply sum_le_sum
  intro k _
  by_cases ht : touches q f i j k = true
  · have hu : touches q g i j k = true := by
      simp only [touches,Bool.and_eq_true,Bool.or_eq_true] at ht ⊢
      exact ⟨ht.1,ht.2.imp (h _ _) (h _ _)⟩
    rw [ht,hu]
  · simp [Bool.eq_false_iff.mpr ht]

theorem actual (q : ℕ) (W : Marking) (i j : Label) :
    tally q (mark W) i j = lost q W i j := by
  rw [sum_tally,lost,lostSet]
  have hb : (∑ k, if Price.touches q k (W k) i j then 1 else 0 : ℕ) =
      (univ.filter fun k => Price.touches q k (W k) i j).card := by simp
  rw [← hb]
  apply sum_congr rfl
  intro k _
  by_cases h : touches q (mark W) i j k = true
  · have he : Price.touches q k (W k) i j := by
      simpa only [touches,Price.touches,Bool.and_eq_true,Bool.or_eq_true,marked,and_assoc] using h
    simp [he,h]
  · have he : ¬Price.touches q k (W k) i j := by
      simpa only [touches,Price.touches,Bool.and_eq_true,Bool.or_eq_true,marked,and_assoc] using h
    simp [he,Bool.eq_false_iff.mpr h]

def row (L : Limits) (n : Input) (M : Cal.Batch.Weights) (i j : Label) (z : TypeKey) : Bool :=
  if Nat.beq (L.begin i j) 0 && Nat.beq (L.stop i j) 128 then Input.stage n M i j z else
    Clip.check (get M i j) ((record n.base).cost i j z) z.index
      (Input.totalAt n.A i j) (Input.totalAt n.B i j) (L.begin i j) (L.stop i j)

def outer (q : ℕ) (L : Limits) (n : Input) (M : Cal.Batch.Weights) (i j : Label) : Bool :=
  let c := Direct.Fast.count (Nat.land (Quick.neighbors q i) (Quick.neighbors q j))
  frcN (tally q L.required i j) fun a =>
  frcN (tally q L.allowed i j) fun b =>
  allBelow (fun h =>
    if Nat.ble a h && Nat.ble h b then row L n M i j ⟨false,c,h,false⟩ else true) (c+1)

def pair (q : ℕ) (L : Limits) (n : Input) (i j : Label) :=
  if edge q i j then Input.frame q n i j else outer q L n (matrix n.base) i j

def valid (q : ℕ) (L : Limits) (n : Input) : Bool :=
  Nat.blt q (Nat.shiftLeft 1 234) &&
  Nat.beq (Input.route q n n.na) n.A && Nat.beq (Input.route q n n.nb) n.B &&
  allPairs (fun i j => !(Nat.blt i.val j.val) || pair q L n i j)

variable {q : ℕ} {L : Limits} {n : Input} {D : Cell} {W : Marking} {i j : Label}

theorem graph (h : valid q L n = true) : q < 2^234 :=
  (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).1).trans_eq (Nat.one_shiftLeft _)

theorem checked (h : valid q L n = true) (e : i < j) :
    pair q L n i j = true :=
  ((Bool.or_eq_true _ _).mp (allPairs_sound (Bool.and_eq_true_iff.mp h).2 i j)).resolve_left
    (fun f => Bool.false_ne_true (((Bool.not_eq_true' _).mp f).symm.trans (Nat.blt_eq.mpr e)))

theorem applied (hc : L.covers q D) (hw : D.PossibleIn q W) (h : valid q L n = true)
    (e : i < j) (he : edge q i j = false) :
    row L n (matrix n.base) i j (select q W i j) = true := by
  have test := checked h e
  have hg := graph h
  simp only [pair,he,Bool.false_eq_true,if_false,outer,Quick.neighbors,Direct.Wide.neigh_eq hg,
     Direct.Fast.common_eq',Packed.Fast.force] at test
  have hz := hw.1.simple i j e
  have hlo := (monotone q (hc W hw).1 i j).trans_eq (actual q W i j)
  have hhi := (actual q W i j).symm.trans_le (monotone q (hc W hw).2.1 i j)
  have ht := (allBelow_iff _ _).mp test (lost q W i j) (Nat.lt_succ_of_le hz.1.1)
  have hr : (Nat.ble (tally q L.required i j) (lost q W i j) &&
      Nat.ble (lost q W i j) (tally q L.allowed i j)) = true :=
    Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hlo,Nat.ble_eq.mpr hhi⟩
  have hweak : mark W i j = false := Bool.eq_false_iff.mpr fun hm =>
    Bool.false_ne_true (he.symm.trans (hz.1.2.2.2 hm).1)
  rw [if_pos hr] at ht
  unfold mark at hweak
  simpa only [select,he,hweak] using ht

end T22.Price.Chart.Forest.Outer
