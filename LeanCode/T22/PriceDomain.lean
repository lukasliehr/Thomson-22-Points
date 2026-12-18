import T22.PricePaths

/-! The seventy scalar price intervals of the insertion family. -/
noncomputable section
namespace T22.Price
open Rank Rank.Labels
open scoped RealInnerProductSpace

structure TypeKey where
  adjacent : Bool
  common : ℕ
  gone : ℕ
  weak : Bool

namespace TypeKey

def index (z : TypeKey) : ℕ :=
  if z.adjacent then (if z.weak then 3 else z.gone)
  else 4 + z.common * (z.common+1) / 2 + z.gone

def lower (z : TypeKey) : ℝ :=
  if z.adjacent then
    if z.weak then 0.334978 else
      if z.gone = 0 then 0.475 else if z.gone = 1 then 0.515 else 0.626
  else floor z.common z.gone

def upper (z : TypeKey) : ℝ :=
  if z.adjacent then
    if z.weak then 0.475 else 0.795
  else if z.common-z.gone = 0 then 0.115 else if z.common-z.gone = 1 then 0.435 else 0.475

def admissible (z : TypeKey) : Prop :=
  z.gone ≤ z.common ∧ z.common ≤ 10 ∧ (z.adjacent = true → z.common = 2) ∧
    (z.weak = true → z.adjacent = true ∧ z.gone = 0)

def allowed (z : TypeKey) (q : ℕ) (i j : Label) :=
  z.admissible ∧ z.adjacent = edge q i j ∧ z.common = Rank.common q i j ∧
    (z.weak = true → Rank.degree q i ≠ 4 ∧ Rank.degree q j ≠ 4)

end TypeKey

variable {Y : Config} {q : ℕ} {i j : Label}

def keyOf (Y : Config) (q : ℕ) (i j : Label) : TypeKey :=
  ⟨edge q i j, Rank.common q i j, lost q (actual Y q) i j, decide (j ∈ actual Y q i)⟩

theorem key_allowed (hy : Census.State Y q) (h : i < j) :
    (keyOf Y q i j).allowed q i j :=
  ⟨⟨(Nat.le_add_right _ _).trans_eq (lost_eq hy i j),
     (common_le q i j).trans (hy.deg i).2, hy.adj i j h,
     fun e => let m : j ∈ actual Y q i := of_decide_eq_true e
              ⟨(inserted.mp m).1, inserted_keeps hy m⟩⟩,rfl,rfl,
    fun e => let m : j ∈ actual Y q i := of_decide_eq_true e
             ⟨noFour hy (reverse.mp m),noFour hy m⟩⟩

theorem contact_lower (hb : Compatible Y q) (h : i < j) (hlo : 0.475 ≤ ⟪Y i,Y j⟫)
    (n : ℕ) (he : n + DrawingCounts.common Y i j = 2) :
    (if n = 0 then 0.475 else if n = 1 then 0.515 else 0.626) ≤ ⟪Y i,Y j⟫ :=
  if h0 : n = 0 then by simpa only [if_pos h0] using hlo
  else if h1 : n = 1 then
    have hh := hb.gaps.single_rim (DrawingCounts.mem_neighbors.mpr ⟨h.ne.symm,hlo⟩) (by omega)
    by simpa only [if_neg h0,if_pos h1] using hh.le
  else
    have hh := hb.gaps.double_rim (DrawingCounts.mem_neighbors.mpr ⟨h.ne.symm,hlo⟩) (by omega)
    by simpa only [if_neg h0,if_neg h1] using hh.le

theorem nonedge_upper (hb : Compatible Y q) (h : i < j) (ht : ⟪Y i,Y j⟫ ≤ 0.475) :
    ⟪Y i,Y j⟫ ≤
      (if DrawingCounts.common Y i j = 0 then 0.115 else
        if DrawingCounts.common Y i j = 1 then 0.435 else 0.475) :=
  if h0 : DrawingCounts.common Y i j = 0 then
    have h1 : ⟪Y i,Y j⟫ ≤ 0.115 := le_of_not_gt fun b =>
      have h2 := hb.gaps.one i j h.ne ⟨b.le,ht.trans (by norm_num)⟩
      by omega
    by simpa only [if_pos h0] using h1
  else if h1 : DrawingCounts.common Y i j = 1 then
    have h2 : ⟪Y i,Y j⟫ ≤ 0.435 := le_of_not_gt fun b =>
      have h3 := hb.gaps.two i j h.ne ⟨b.le,ht.trans (by norm_num)⟩
      by omega
    by simpa only [if_neg h0,if_pos h1] using h2
  else by simpa only [if_neg h0,if_neg h1] using ht


theorem key_interval (hy : Census.State Y q) (hb : Compatible Y q) (h : i < j) :
    ⟪Y i,Y j⟫ ∈ Set.Icc (keyOf Y q i j).lower (keyOf Y q i j).upper :=
  if e : edge q i j = true then
    if m : j ∈ actual Y q i then by
      simpa only [Set.mem_Icc, keyOf, TypeKey.lower, TypeKey.upper, e, m, decide_true, if_true] using
        (show 0.334978 ≤ ⟪Y i,Y j⟫ ∧ ⟪Y i,Y j⟫ ≤ 0.475 from
          ⟨hy.edgeLo i j e,(inserted.mp m).2.le⟩)
    else
      have t : 0.475 ≤ ⟪Y i,Y j⟫ := le_of_not_gt fun l => m (inserted.mpr ⟨e,l⟩)
      have he := (lost_eq hy i j).trans (hy.adj i j h e)
      have hh := contact_lower hb h t _ he
      by simpa only [Set.mem_Icc, keyOf, TypeKey.lower, TypeKey.upper, e, m, decide_false,
        if_true, Bool.false_eq_true, if_false] using And.intro hh (hy.cap _ _ h.ne)
  else
    have he : Rank.common q i j - lost q (actual Y q) i j = DrawingCounts.common Y i j :=
      Nat.sub_eq_of_eq_add ((lost_eq hy i j).symm.trans (add_comm _ _))
    have hu := nonedge_upper hb h (hy.nonedge i j h (Bool.eq_false_iff.mpr e))
    by simpa only [Set.mem_Icc, keyOf, TypeKey.lower, TypeKey.upper, Bool.eq_false_iff.mpr e, Bool.false_eq_true, if_false, he] using
       And.intro (paths hy i j) hu

end T22.Price
