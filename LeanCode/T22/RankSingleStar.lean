import T22.RankTicketPrice
import T22.PriceStarKernel

/-! Eight small-margin rows. On each, the improvement at one chosen
vertex suffices. Each allowed choice is checked separately at that
vertex, with no restriction on the remaining insertion decisions. -/
noncomputable section
namespace T22.Rank.Direct.Second
open CAP CAP.Enum Census Labels Price.Replay Finset

structure StarRow where
  pivot : Label
  contactHint : ℕ
  insertHint : ℕ
  bonus : ℕ

namespace StarRow
variable (s : StarRow) (r : Ticket)

def alternative (weak : Bool) : Ticket :=
  {r with hint := if weak then s.insertHint else s.contactHint}

def pick (b : Bool) : Mode := if b then .weak else .strong

def change (b : Bool) (i j : Label) : ℤ :=
  (price (pick b) (s.alternative r b) i j : ℤ) - price .joint r i j

def delta (f : Flag) (j : Label) : ℤ :=
  if edge r.graph s.pivot j then s.change r (f j) (min s.pivot j) (max s.pivot j) else 0

def branch (f : Flag) :=
  !(legal r.graph (degree r.graph s.pivot)
    (marked (neighborhood r.graph s.pivot) f)) ||
  decide ((s.bonus:ℤ) ≤ total (s.delta r f))

def certified :=
  check .joint r s.bonus &&
  walk (s.branch r) (neighborhood r.graph s.pivot) (fun _ => false)

variable {s r} {Y : Config}

theorem lower (h : s.certified r = true) (hy : State Y r.graph)
    (hb : Price.Compatible Y r.graph) :
    (s.bonus:ℤ) ≤ ∑ j, s.delta r (flags (Price.actual Y r.graph s.pivot)) j :=
  have ha := Price.allowed_actual hy hb s.pivot
  have hp := walk_sound (s.branch r) (Price.actual Y r.graph s.pivot)
    _ _ (Bool.and_eq_true_iff.mp h).2
    (fun _ he => False.elim (Bool.false_ne_true he))
    (fun i hi he => False.elim (he (mem.mpr ((Price.neighbor _ _ _).mp (ha.1 hi)))))
  by simpa only [branch, legal_marked ha, Bool.not_true, Bool.false_or, decide_eq_true_eq,
     total_eq] using hp

def improve (s : StarRow) (r : Ticket) (Y : Config) (i j : Label) : ℝ :=
  if i = s.pivot then
    (s.delta r (flags (Price.actual Y r.graph s.pivot)) j:ℝ) / 2^38
  else 0

def fee (s : StarRow) (r : Ticket) (Y : Config) (i j : Label) :=
  paid .joint r i j + (s.improve r Y i j + s.improve r Y j i)

theorem total_fee (h : s.certified r = true) (hy : State Y r.graph)
    (hb : Price.Compatible Y r.graph) :
    pairs (paid .joint r) + s.bonus/2^38 ≤ pairs (s.fee r Y) :=
  let d := s.delta r (flags (Price.actual Y r.graph s.pivot))
  have hz : d s.pivot = 0 := by simp [d,delta,edge_diag]
  have sum : ∑ i, ∑ j ∈ univ.erase i, s.improve r Y i j = ((∑ j, d j : ℤ) : ℝ)/2^38 :=
    calc
      _ = ∑ j ∈ univ.erase s.pivot, (d j : ℝ)/2^38 := by
        rw [sum_eq_single s.pivot]
        · simp [improve,d]
        · exact fun i _ hi => by simp [improve,hi]
        · simp
      _ = _ := by
        have hi := sum_erase_add (univ : Finset Label) d (mem_univ s.pivot)
        rw [hz, add_zero] at hi
        rw [← hi, Int.cast_sum, sum_div]
  by
    unfold fee
    rw [pairs_add,directed_sum,sum]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (by exact_mod_cast lower h hy hb) (by positivity))

theorem change_eq (s : StarRow) (r : Ticket) (b : Bool) (i j : Label) :
    paid .joint r i j + (s.change r b i j:ℝ)/2^38 =
      paid (pick b) (s.alternative r b) i j := by
  simp only [paid,change,Int.cast_sub,Int.cast_natCast]
  ring

theorem alternative_le (s : StarRow) (hy : State Y r.graph) (hv : valid r.factor = true)
    {i j : Label} (ij : i < j) (e : edge r.graph i j = true) :
    paid (pick (flags (Price.actual Y r.graph i) j))
      (s.alternative r (flags (Price.actual Y r.graph i) j)) i j ≤
      scaled 292 r.graph Y i j - (G Y i j)^2 + 2 * (Z r.factor i j * G Y i j) :=
  pair_le (r := s.alternative r (flags (Price.actual Y r.graph i) j)) hy hv ij
    (by
      by_cases marked : j ∈ Price.actual Y r.graph i
      · simpa only [flags,decide_true,marked,pick,if_true,alternative] using! weak hy marked
      · simpa only [flags,decide_false,marked,pick,Bool.false_eq_true,if_false,alternative] using!
          strong hy ij e marked)

theorem costs (s : StarRow) (hy : State Y r.graph) (hv : valid r.factor = true) :
    supports Y (Z r.factor) (scaled 292 r.graph Y) (s.fee r Y) :=
  fun i j ij =>
    have joint := pair_le (m := .joint) hy hv ij (joint hy ij)
    have rev : flags (Price.actual Y r.graph j) i = flags (Price.actual Y r.graph i) j :=
      by simp only [flags, Price.reverse (i := j) (j := i)]
    by
      by_cases e : edge r.graph i j = true
      · by_cases hi : i = s.pivot
        · simp only [fee,improve,if_neg ij.ne',← hi,delta,e,if_true,
            min_eq_left ij.le,max_eq_right ij.le,add_zero,change_eq]
          exact s.alternative_le hy hv ij e
        · by_cases hj : j = s.pivot
          · simp only [fee,improve,if_neg ij.ne,← hj,delta,edge_swap r.graph j i,e,if_true,
              min_eq_right ij.le,max_eq_left ij.le,rev,zero_add,change_eq]
            exact s.alternative_le hy hv ij e
          · simpa [fee,improve,hi,hj] using! joint
      · have hi : s.improve r Y i j = 0 :=
          if h : i = s.pivot then by simp [improve,← h,delta,e] else by simp [improve,h]
        have hj : s.improve r Y j i = 0 :=
          if h : j = s.pivot then by simp [improve,← h,delta,edge_swap r.graph j i,e] else by simp [improve,h]
        simpa only [fee,hi,hj,add_zero] using! joint

theorem impossible (hy : State Y r.graph) (hb : Price.Compatible Y r.graph)
    (h : s.certified r = true) : False :=
  have hc := (Bool.and_eq_true_iff.mp h).1
  eliminate hc hy (s.costs hy (decode _ hc).1) (total_fee h hy hb)

end StarRow
end T22.Rank.Direct.Second
