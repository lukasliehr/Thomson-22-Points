import T22.ParamForest
import T22.ParamOuterRoute

/-! A nonedge split at c/64-1 intersects precisely a closed interval
of chord segments. Only segments separated by a strict inequality may
be discarded. -/
noncomputable section
namespace T22.Price.Chart.Forest.Clip
open CAP CAP.Enum
open Cal (basis J Segment row)
open Nonedge (points lane lane_lt lane_score word_eq offset packedWord)
open Lanes (Order left right every every_spec)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def grid : ℤ := Cal.Core.grid

def active (d a b : ℕ) (s : Segment) :=
  decide (32 * left (basis d) s ^ 2 ≤ (128-(a:ℤ))*grid^2) &&
  decide ((128-(b:ℤ))*grid^2 ≤ 32 * right (basis d) s ^ 2)

def selected (d a b x : ℕ) :=
  every fun s => !active d a b s ||
    every fun j => Nat.ble (Nat.shiftLeft 1 63) (slot 64 x (row s j))

def check (z : Order → ℤ) (m : ℤ) (d A B a b : ℕ) : Bool :=
  Nat.ble 4 d && Nat.blt d 49 && decide (0 ≤ offset z m A B) &&
  Nat.blt ((offset z m A B).toNat + Cal.mass z*2^29 + (A+B)*2^29) (1 <<< 64) &&
  frcN (packedWord z m (basis d) (Nonedge.info d) A B) (selected d a b)

variable {d A B a b : ℕ} {z : Order → ℤ} {m : ℤ}

theorem checked_range (h : check z m d A B a b = true) : 4 ≤ d ∧ d < 49 :=
  let k := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1).1
  ⟨Nat.ble_eq.mp k.1,Nat.blt_eq.mp k.2⟩

theorem score {s : Segment} (h : check z m d A B a b = true)
    (hs : active d a b s = true) (j : J) :
    m ≤ points z (Cal.Core.p' (basis d) s j) (Cal.Core.q' (basis d) s j) A B
      (Nonedge.length (Nonedge.info d).upper (row s j))
      (Nonedge.length (Nonedge.info d).lower (row s j)) := by
  have hd := checked_range h
  have ha := Cal.accurate hd.2
  have hc := Nonedge.certified hd.1 hd.2
  obtain ⟨hk,hp⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx,hu⟩ := Bool.and_eq_true_iff.mp hk
  have ho := (Bool.and_eq_true_iff.mp hx).2
  rw [Packed.Fast.force] at hp
  have hf := every_spec (((Bool.or_eq_true _ _).mp (every_spec hp s)).resolve_left
    (by rw [hs];decide)) j
  rw [←word_eq ha hc,slot_packSum _ _ _ (fun _ hj =>
    lane_lt ha hc hj (by simpa only [Nat.one_shiftLeft] using Nat.blt_eq.mp hu)) _ (row s j).isLt] at hf
  have ht : 2^63 ≤ lane z m d A B (row s j) :=
    by simpa only [Nat.shiftLeft_eq',Nat.one_shiftLeft] using Nat.ble_eq.mp hf
  have he := Nonedge.lane_score (z := z) (m := m) (A := A) (B := B) ha
    (of_decide_eq_true ho) (row s j)
  unfold Cal.Core.p' Cal.Core.q' Lanes.p Lanes.q
  omega

theorem meets {r t : ℝ} {s : Segment} (ha : Cal.Accurate d)
    (hl : (left (basis d) s:ℝ) ≤ grid*r) (hu : grid*r ≤ (right (basis d) s:ℝ))
    (hr : 0 < r) (he : r^2 = 2-2*t) (h₁ : (a:ℝ) ≤ 64*(1+t))
    (h₂ : 64*(1+t) ≤ (b:ℝ)) : active d a b s = true := by
  have hg : (0:ℝ) < grid := by norm_num [grid,Cal.Core.grid,Basis.grid]
  have hx : (0:ℝ) ≤ (left (basis d) s:ℝ) := by
    have b₁ := ha.narrow.1
    have b₂ := ha.narrow.2.1
    change 0 ≤ ((32*(basis d).lo + (s.val:ℤ)*((basis d).hi-(basis d).lo):ℤ):ℝ)
    have h0 : 0 ≤ 32*(basis d).lo + (s.val:ℤ)*((basis d).hi-(basis d).lo) :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr b₂))
    exact_mod_cast h0
  have g := mul_nonneg hg.le hr.le
  have l₁ := (sq_le_sq₀ hx g).mpr hl
  have l₂ := (sq_le_sq₀ g (g.trans hu)).mpr hu
  have he' := congrArg (fun y : ℝ => (grid:ℝ)^2*y) he
  have hv := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (grid:ℝ))
  have hw := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (grid:ℝ))
  simp only [active,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith only [l₁,he',hv]
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith only [l₂,he',hw]

theorem bound {v : TypeKey} {t : ℝ} (hv : v.admissible)
    (hc : check z m v.index A B a b = true)
    (ht : t ∈ Set.Icc v.lower v.upper) (h₁ : (a:ℝ) ≤ 64*(1+t))
    (h₂ : 64*(1+t) ≤ (b:ℝ)) :
    (m:ℝ)/2^56 + (A*Chart.plus t+B*Chart.minus t)/2^30 ≤ (Chart.minus t)⁻¹ -
      2*(∑ i, (z i:ℝ)*Rank.leg (i.val+1) t)/2^30 := by
  have hd := checked_range hc
  have ha := Cal.accurate hd.2
  have hp := Nonedge.valid_products ht
  let r := Chart.minus t
  have hw : 0 < 2-2*t := by linarith only [hp.2]
  have hr : 0 < r := Real.sqrt_pos.mpr hw
  have e : r^2 = 2-2*t := Real.sq_sqrt hw.le
  have he : (Chart.plus t)^2 = 4-r^2 :=
    (Real.sq_sqrt (by linarith only [hp.1] : 0 ≤ 2+2*t)).trans (by linarith only [e])
  have hb := Cal.contained ha hv ht hr e
  obtain ⟨i,hi,hl,hu⟩ := Lanes.locate _ _ hb.1 31 hb.2
  obtain ⟨x,y,hx,hy,hs,hp'⟩ := Lanes.barycentric hl hu
  let s : Segment := ⟨i,Nat.lt_succ_of_le hi⟩
  let T := Nonedge.base (basis v.index) ha.good s hx hy hs hp'
  have hlens := Nonedge.lengths (Nonedge.certified hd.1 hd.2) ha.good s hx hy hs hp' hr he
  have active' := meets (s := s) ha hl hu hr e h₁ h₂
  have claim := Nonedge.cost_le T z (A := A) (B := B) (m := m)
    (u := fun j => Nonedge.length (Nonedge.info v.index).upper (row s j))
    (v := fun j => Nonedge.length (Nonedge.info v.index).lower (row s j)) hlens.1 hlens.2 hr
    (score hc active')
  simpa only [show 1-r^2/2=t by linarith only [e]] using claim

end T22.Price.Chart.Forest.Clip
#print axioms T22.Price.Chart.Forest.Clip.bound
