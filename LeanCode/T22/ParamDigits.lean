import T22.ParamDef
import T22.ParamData
import CAP.Root.Sound
import Mathlib.Tactic.NormNum

/-! Inclusion of the decimal intervals in the E7 and E6 input balls,
and the strict inclusion of the output ball in the energy interval. -/
noncomputable section
namespace T22.Param
open CAP.Interval

set_option exponentiation.threshold 500

def val (b : ℕ) : ℝ := ((b : ℝ) - 2 ^ (cfg.W - 1)) / 2 ^ cfg.p
def enc (m r : ℕ) (x : ℝ) : Prop := Enc cfg.p (2 ^ (cfg.W - 1)) m r x
def low (m r : ℕ) : ℝ := ((m : ℝ) - ((2 ^ (cfg.W - 1) : ℕ) : ℝ) - r) / 2 ^ cfg.p
def high (m r : ℕ) : ℝ := ((m : ℝ) - ((2 ^ (cfg.W - 1) : ℕ) : ℝ) + r) / 2 ^ cfg.p

theorem enc_of {m r : ℕ} {x : ℝ} (a : low m r ≤ x) (b : x ≤ high m r) : enc m r x :=
  (CAP.Root.enc_iff_mem_Icc _ _ _ _ _).2 ⟨a,b⟩

theorem wideLo : low center radius ≤ 1996 / 10000 := by norm_num [low, center, radius, cfg]
theorem wideHi : 1998 / 10000 ≤ high center radius := by norm_num [high, center, radius, cfg]
theorem sLo : s₀ < val left := by norm_num [s₀, val, left, cfg]
theorem sHi : val right < s₀ + 1 / 10^104 := by norm_num [s₀, val, right, cfg]
theorem subLo : 1996 / 10000 ≤ s₀ := by norm_num [s₀]
theorem subHi : s₀ + 1 / 10^104 ≤ 1998 / 10000 := by norm_num [s₀]
theorem narrowLo : low ncenter nradius ≤ s₀ := by norm_num [low, ncenter, nradius, cfg, s₀]
theorem narrowHi : s₀ + 1 / 10^104 ≤ high ncenter nradius := by norm_num [high, ncenter, nradius, cfg, s₀]
theorem eLo : E₀ < val lower := by norm_num [E₀, val, lower, cfg]
theorem eHi : val upper < E₀ + 1 / 10^100 := by norm_num [E₀, val, upper, cfg]

theorem wideEnc {x : ℝ} (h : x ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000)) :
    enc center radius x := enc_of (wideLo.trans h.1) (h.2.trans wideHi)

theorem narrowEnc {x : ℝ} (h : x ∈ Set.Icc s₀ (s₀ + 1 / 10^104)) :
    enc ncenter nradius x := enc_of (narrowLo.trans h.1) (h.2.trans narrowHi)

theorem packed {x : ℝ} (h : enc ncenter nradius x) (i : ℕ) (hi : i < 1) :
    Enc cfg.p (2 ^ (cfg.W - 1)) (CAP.slot cfg.W pack (2 * i))
      (CAP.slot cfg.W pack (2 * i + 1)) ([x].getD i 0) :=
  (Nat.lt_one_iff.mp hi).symm ▸ (show Enc cfg.p (2 ^ (cfg.W - 1))
    (CAP.slot cfg.W pack (2 * 0)) (CAP.slot cfg.W pack (2 * 0 + 1)) ([x].getD 0 0) from h)
end T22.Param
