import T22.RankPath
import T22.RankClass

/-! Exact type and product interval of each unordered pair. -/
noncomputable section
namespace T22.Rank
open Labels Scalar
open scoped RealInnerProductSpace

def kind (q : ℕ) (i j : Label) : Kind :=
  ⟨(edge q i j).toNat, min (degree q i) (degree q j)-4,
     max (degree q i) (degree q j)-4, common q i j⟩

theorem kind_key (q : ℕ) (i j : Label) : (kind q i j).key = pairType q i j := rfl

variable {q : ℕ} {Y : Config} {i j : Label}

theorem kind_valid (h : ValidCounts q) (hij : i < j) : (kind q i j).valid :=
  have hi := h.deg i
  have hj := h.deg j
  have hc := common_le q i j
  have hd := (common_swap q i j).trans_le (common_le q j i)
  have he := h.adj i j hij
  by cases e : edge q i j <;> simp [e,Kind.valid,kind] at he ⊢ <;> omega

private theorem nonedge_contains (v : Kind) {t : ℝ} (he : v.e = 0)
    (hl : pathLow v.c ≤ t) (hu : t ≤ (Kind.cutoff v.c : ℝ) / 1000) :
    v.contains t :=
  have hd : 0 < 10^9 * (205 + 795*(v.c:ℝ)) := by positivity
  have ha := (div_le_iff₀ hd).mp (sub_le_iff_le_add.mp hl)
  have hb := mul_le_mul_of_nonneg_right hu hd.le
  by
    simp only [Kind.contains, Kind.interval, if_pos he, Kind.rise, Int.cast_sub,
      Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
    constructor <;> linarith only [ha,hb]

theorem kind_contains (hy : admissible Y) (hm : Mesh Y q) (hij : i < j) :
    (kind q i j).contains ⟪Y i,Y j⟫ :=
  match he : edge q i j with
  | false =>
    nonedge_contains _ (by simp [kind, he]) (cauchy hy hm i j)
      (if h0 : common q i j = 0 then
        by simpa [kind, Kind.cutoff, h0, show (0.115:ℝ) = 115/1000 by norm_num]
           using! hm.gapZero i j hij he h0
       else if h1 : common q i j = 1 then
        by simpa [kind, Kind.cutoff, h1, show (0.435:ℝ) = 435/1000 by norm_num]
           using! hm.gapOne i j hij he h1
       else
        by simpa [kind, Kind.cutoff, h0, h1, show (0.475:ℝ) = 475/1000 by norm_num]
           using! hm.nonedge i j hij he)
  | true =>
    have hi := hm.deg i
    have hj := hm.deg j
    have hu := hm.cap i j hij.ne
    if h : min (degree q i) (degree q j) - 4 = 0 then
      have hl := hm.full i j hij he (by omega)
      by
        norm_num [Kind.contains, Kind.interval, kind, he, h]
        constructor <;> linarith
    else
      have hl := hm.edgeLo i j he
      by
        norm_num [Kind.contains, Kind.interval, kind, he, h]
        constructor <;> linarith

end T22.Rank
