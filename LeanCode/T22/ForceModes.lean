import T22.ForceRadials

open Real
open scoped RealInnerProductSpace
noncomputable section
namespace T22.Force

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


private theorem regroup (n m k : ℕ) (hn : n = k + m) (c a b f g : ℝ) :
    (c*a^n*b^m)*(f*g) = c*(a^k*f)*((a*b)^m*g) := by
  rw [hn, pow_add, mul_pow]
  ring

private theorem twiceRoot {t : ℝ} (h : 0 < t) :
    2 * (√(t/2))^2 = t := by
  rw [Real.sq_sqrt (by linarith : 0 ≤ t/2)]
  ring

private theorem root_pos {t : ℝ} (h : 0 < t) : 0 < √(t/2) :=
  Real.sqrt_pos.mpr (by linarith)

def mode1m0 (A B P Q : ℝ) :=
  radial1m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode1m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^1 * (√((1-t)/2))^0) *
       (amp1m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 4 * mode1m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 1 0 1 rfl,
    radial1m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode1m0, axisA, axisB]
  ring

def mode2m0 (A B P Q : ℝ) :=
  radial2m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode2m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^2 * (√((1-t)/2))^0) *
       (amp2m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 32 * mode2m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 2 0 2 rfl,
    radial2m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode2m0, axisA, axisB]
  ring

def mode2m2 (A B P Q : ℝ) :=
  radial2m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode2m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^2 * (√((1-t)/2))^2) *
       (amp2m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 32 * mode2m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 2 2 0 rfl,
    radial2m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode2m2, axisA, axisB]
  ring

def mode3m0 (A B P Q : ℝ) :=
  radial3m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode3m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^3 * (√((1-t)/2))^0) *
       (amp3m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 128 * mode3m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 3 0 3 rfl,
    radial3m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode3m0, axisA, axisB]
  ring

def mode3m2 (A B P Q : ℝ) :=
  radial3m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode3m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^3 * (√((1-t)/2))^2) *
       (amp3m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 128 * mode3m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 3 2 1 rfl,
    radial3m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode3m2, axisA, axisB]
  ring

def mode4m0 (A B P Q : ℝ) :=
  radial4m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode4m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^4 * (√((1-t)/2))^0) *
       (amp4m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 2048 * mode4m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 4 0 4 rfl,
    radial4m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode4m0, axisA, axisB]
  ring

def mode4m2 (A B P Q : ℝ) :=
  radial4m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode4m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^4 * (√((1-t)/2))^2) *
       (amp4m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 1024 * mode4m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 4 2 2 rfl,
    radial4m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode4m2, axisA, axisB]
  ring

def mode4m4 (A B P Q : ℝ) :=
  radial4m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode4m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^4 * (√((1-t)/2))^4) *
       (amp4m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 1024 * mode4m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 4 4 0 rfl,
    radial4m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode4m4, axisA, axisB]
  ring

def mode5m0 (A B P Q : ℝ) :=
  radial5m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode5m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^5 * (√((1-t)/2))^0) *
       (amp5m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 8192 * mode5m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 5 0 5 rfl,
    radial5m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode5m0, axisA, axisB]
  ring

def mode5m2 (A B P Q : ℝ) :=
  radial5m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode5m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^5 * (√((1-t)/2))^2) *
       (amp5m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 4096 * mode5m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 5 2 3 rfl,
    radial5m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode5m2, axisA, axisB]
  ring

def mode5m4 (A B P Q : ℝ) :=
  radial5m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode5m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^5 * (√((1-t)/2))^4) *
       (amp5m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 4096 * mode5m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 5 4 1 rfl,
    radial5m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode5m4, axisA, axisB]
  ring

def mode6m0 (A B P Q : ℝ) :=
  radial6m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode6m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^6 * (√((1-t)/2))^0) *
       (amp6m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 65536 * mode6m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 6 0 6 rfl,
    radial6m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode6m0, axisA, axisB]
  ring

def mode6m2 (A B P Q : ℝ) :=
  radial6m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode6m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^6 * (√((1-t)/2))^2) *
       (amp6m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 65536 * mode6m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 6 2 4 rfl,
    radial6m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode6m2, axisA, axisB]
  ring

def mode6m4 (A B P Q : ℝ) :=
  radial6m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode6m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^6 * (√((1-t)/2))^4) *
       (amp6m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 32768 * mode6m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 6 4 2 rfl,
    radial6m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode6m4, axisA, axisB]
  ring

def mode6m6 (A B P Q : ℝ) :=
  radial6m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode6m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^6 * (√((1-t)/2))^6) *
       (amp6m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 32768 * mode6m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 6 6 0 rfl,
    radial6m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode6m6, axisA, axisB]
  ring

def mode7m0 (A B P Q : ℝ) :=
  radial7m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode7m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^7 * (√((1-t)/2))^0) *
       (amp7m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 262144 * mode7m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 7 0 7 rfl,
    radial7m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode7m0, axisA, axisB]
  ring

def mode7m2 (A B P Q : ℝ) :=
  radial7m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode7m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^7 * (√((1-t)/2))^2) *
       (amp7m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 262144 * mode7m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 7 2 5 rfl,
    radial7m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode7m2, axisA, axisB]
  ring

def mode7m4 (A B P Q : ℝ) :=
  radial7m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode7m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^7 * (√((1-t)/2))^4) *
       (amp7m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 131072 * mode7m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 7 4 3 rfl,
    radial7m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode7m4, axisA, axisB]
  ring

def mode7m6 (A B P Q : ℝ) :=
  radial7m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode7m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^7 * (√((1-t)/2))^6) *
       (amp7m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 131072 * mode7m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 7 6 1 rfl,
    radial7m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode7m6, axisA, axisB]
  ring

def mode8m0 (A B P Q : ℝ) :=
  radial8m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode8m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^8 * (√((1-t)/2))^0) *
       (amp8m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 8388608 * mode8m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 8 0 8 rfl,
    radial8m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode8m0, axisA, axisB]
  ring

def mode8m2 (A B P Q : ℝ) :=
  radial8m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode8m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^8 * (√((1-t)/2))^2) *
       (amp8m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 2097152 * mode8m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 8 2 6 rfl,
    radial8m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode8m2, axisA, axisB]
  ring

def mode8m4 (A B P Q : ℝ) :=
  radial8m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode8m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^8 * (√((1-t)/2))^4) *
       (amp8m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 2097152 * mode8m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 8 4 4 rfl,
    radial8m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode8m4, axisA, axisB]
  ring

def mode8m6 (A B P Q : ℝ) :=
  radial8m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode8m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^8 * (√((1-t)/2))^6) *
       (amp8m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 1048576 * mode8m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 8 6 2 rfl,
    radial8m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode8m6, axisA, axisB]
  ring

def mode8m8 (A B P Q : ℝ) :=
  radial8m8 A P * wave8 (azX B P) (azW A P Q)

theorem mode8m8_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^8 * (√((1-t)/2))^8) *
       (amp8m8 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 8) =
    c / 1048576 * mode8m8 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 8 8 0 rfl,
    radial8m8_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave8_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode8m8, axisA, axisB]
  ring

def mode10m0 (A B P Q : ℝ) :=
  radial10m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode10m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^0) *
       (amp10m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 268435456 * mode10m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 0 10 rfl,
    radial10m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m0, axisA, axisB]
  ring

def mode10m2 (A B P Q : ℝ) :=
  radial10m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode10m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^2) *
       (amp10m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 268435456 * mode10m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 2 8 rfl,
    radial10m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m2, axisA, axisB]
  ring

def mode10m4 (A B P Q : ℝ) :=
  radial10m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode10m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^4) *
       (amp10m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 67108864 * mode10m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 4 6 rfl,
    radial10m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m4, axisA, axisB]
  ring

def mode10m6 (A B P Q : ℝ) :=
  radial10m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode10m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^6) *
       (amp10m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 67108864 * mode10m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 6 4 rfl,
    radial10m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m6, axisA, axisB]
  ring

def mode10m8 (A B P Q : ℝ) :=
  radial10m8 A P * wave8 (azX B P) (azW A P Q)

theorem mode10m8_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^8) *
       (amp10m8 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 8) =
    c / 33554432 * mode10m8 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 8 2 rfl,
    radial10m8_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave8_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m8, axisA, axisB]
  ring

def mode10m10 (A B P Q : ℝ) :=
  radial10m10 A P * wave10 (azX B P) (azW A P Q)

theorem mode10m10_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^10 * (√((1-t)/2))^10) *
       (amp10m10 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 10) =
    c / 33554432 * mode10m10 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 10 10 0 rfl,
    radial10m10_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave10_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode10m10, axisA, axisB]
  ring

def mode11m0 (A B P Q : ℝ) :=
  radial11m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode11m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^0) *
       (amp11m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 1073741824 * mode11m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 0 11 rfl,
    radial11m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m0, axisA, axisB]
  ring

def mode11m2 (A B P Q : ℝ) :=
  radial11m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode11m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^2) *
       (amp11m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 1073741824 * mode11m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 2 9 rfl,
    radial11m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m2, axisA, axisB]
  ring

def mode11m4 (A B P Q : ℝ) :=
  radial11m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode11m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^4) *
       (amp11m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 268435456 * mode11m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 4 7 rfl,
    radial11m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m4, axisA, axisB]
  ring

def mode11m6 (A B P Q : ℝ) :=
  radial11m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode11m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^6) *
       (amp11m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 268435456 * mode11m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 6 5 rfl,
    radial11m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m6, axisA, axisB]
  ring

def mode11m8 (A B P Q : ℝ) :=
  radial11m8 A P * wave8 (azX B P) (azW A P Q)

theorem mode11m8_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^8) *
       (amp11m8 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 8) =
    c / 134217728 * mode11m8 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 8 3 rfl,
    radial11m8_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave8_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m8, axisA, axisB]
  ring

def mode11m10 (A B P Q : ℝ) :=
  radial11m10 A P * wave10 (azX B P) (azW A P Q)

theorem mode11m10_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^11 * (√((1-t)/2))^10) *
       (amp11m10 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 10) =
    c / 134217728 * mode11m10 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 11 10 1 rfl,
    radial11m10_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave10_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode11m10, axisA, axisB]
  ring

def mode12m0 (A B P Q : ℝ) :=
  radial12m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode12m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^12 * (√((1-t)/2))^0) *
       (amp12m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 17179869184 * mode12m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 12 0 12 rfl,
    radial12m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode12m0, axisA, axisB]
  ring

def mode12m2 (A B P Q : ℝ) :=
  radial12m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode12m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^12 * (√((1-t)/2))^2) *
       (amp12m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 8589934592 * mode12m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 12 2 10 rfl,
    radial12m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode12m2, axisA, axisB]
  ring

def mode12m4 (A B P Q : ℝ) :=
  radial12m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode12m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^12 * (√((1-t)/2))^4) *
       (amp12m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 8589934592 * mode12m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 12 4 8 rfl,
    radial12m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode12m4, axisA, axisB]
  ring

def mode12m6 (A B P Q : ℝ) :=
  radial12m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode12m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^12 * (√((1-t)/2))^6) *
       (amp12m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 2147483648 * mode12m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 12 6 6 rfl,
    radial12m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode12m6, axisA, axisB]
  ring

def mode12m8 (A B P Q : ℝ) :=
  radial12m8 A P * wave8 (azX B P) (azW A P Q)

theorem mode12m8_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^12 * (√((1-t)/2))^8) *
       (amp12m8 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 8) =
    c / 2147483648 * mode12m8 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 12 8 4 rfl,
    radial12m8_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave8_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode12m8, axisA, axisB]
  ring

def mode12m10 (A B P Q : ℝ) :=
  radial12m10 A P * wave10 (azX B P) (azW A P Q)

theorem mode12m10_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^12 * (√((1-t)/2))^10) *
       (amp12m10 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 10) =
    c / 1073741824 * mode12m10 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 12 10 2 rfl,
    radial12m10_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave10_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode12m10, axisA, axisB]
  ring

def mode12m12 (A B P Q : ℝ) :=
  radial12m12 A P * wave12 (azX B P) (azW A P Q)

theorem mode12m12_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^12 * (√((1-t)/2))^12) *
       (amp12m12 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 12) =
    c / 1073741824 * mode12m12 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 12 12 0 rfl,
    radial12m12_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave12_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode12m12, axisA, axisB]
  ring

def mode13m0 (A B P Q : ℝ) :=
  radial13m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode13m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^13 * (√((1-t)/2))^0) *
       (amp13m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 68719476736 * mode13m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 13 0 13 rfl,
    radial13m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode13m0, axisA, axisB]
  ring

def mode13m2 (A B P Q : ℝ) :=
  radial13m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode13m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^13 * (√((1-t)/2))^2) *
       (amp13m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 34359738368 * mode13m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 13 2 11 rfl,
    radial13m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode13m2, axisA, axisB]
  ring

def mode13m4 (A B P Q : ℝ) :=
  radial13m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode13m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^13 * (√((1-t)/2))^4) *
       (amp13m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 34359738368 * mode13m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 13 4 9 rfl,
    radial13m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode13m4, axisA, axisB]
  ring

def mode13m6 (A B P Q : ℝ) :=
  radial13m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode13m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^13 * (√((1-t)/2))^6) *
       (amp13m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 8589934592 * mode13m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 13 6 7 rfl,
    radial13m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode13m6, axisA, axisB]
  ring

def mode13m8 (A B P Q : ℝ) :=
  radial13m8 A P * wave8 (azX B P) (azW A P Q)

theorem mode13m8_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^13 * (√((1-t)/2))^8) *
       (amp13m8 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 8) =
    c / 8589934592 * mode13m8 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 13 8 5 rfl,
    radial13m8_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave8_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode13m8, axisA, axisB]
  ring

def mode13m10 (A B P Q : ℝ) :=
  radial13m10 A P * wave10 (azX B P) (azW A P Q)

theorem mode13m10_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^13 * (√((1-t)/2))^10) *
       (amp13m10 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 10) =
    c / 4294967296 * mode13m10 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 13 10 3 rfl,
    radial13m10_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave10_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode13m10, axisA, axisB]
  ring

def mode13m12 (A B P Q : ℝ) :=
  radial13m12 A P * wave12 (azX B P) (azW A P Q)

theorem mode13m12_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^13 * (√((1-t)/2))^12) *
       (amp13m12 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 12) =
    c / 4294967296 * mode13m12 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 13 12 1 rfl,
    radial13m12_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave12_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode13m12, axisA, axisB]
  ring

def mode14m0 (A B P Q : ℝ) :=
  radial14m0 A P * wave0 (azX B P) (azW A P Q)

theorem mode14m0_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^14 * (√((1-t)/2))^0) *
       (amp14m0 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 0) =
    c / 549755813888 * mode14m0 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 14 0 14 rfl,
    radial14m0_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave0_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode14m0, axisA, axisB]
  ring

def mode14m2 (A B P Q : ℝ) :=
  radial14m2 A P * wave2 (azX B P) (azW A P Q)

theorem mode14m2_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^14 * (√((1-t)/2))^2) *
       (amp14m2 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 2) =
    c / 549755813888 * mode14m2 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 14 2 12 rfl,
    radial14m2_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave2_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode14m2, axisA, axisB]
  ring

def mode14m4 (A B P Q : ℝ) :=
  radial14m4 A P * wave4 (azX B P) (azW A P Q)

theorem mode14m4_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^14 * (√((1-t)/2))^4) *
       (amp14m4 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 4) =
    c / 274877906944 * mode14m4 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 14 4 10 rfl,
    radial14m4_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave4_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode14m4, axisA, axisB]
  ring

def mode14m6 (A B P Q : ℝ) :=
  radial14m6 A P * wave6 (azX B P) (azW A P Q)

theorem mode14m6_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^14 * (√((1-t)/2))^6) *
       (amp14m6 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 6) =
    c / 274877906944 * mode14m6 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 14 6 8 rfl,
    radial14m6_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave6_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode14m6, axisA, axisB]
  ring

def mode14m8 (A B P Q : ℝ) :=
  radial14m8 A P * wave8 (azX B P) (azW A P Q)

theorem mode14m8_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^14 * (√((1-t)/2))^8) *
       (amp14m8 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 8) =
    c / 68719476736 * mode14m8 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 14 8 6 rfl,
    radial14m8_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave8_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode14m8, axisA, axisB]
  ring

def mode14m10 (A B P Q : ℝ) :=
  radial14m10 A P * wave10 (azX B P) (azW A P Q)

theorem mode14m10_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^14 * (√((1-t)/2))^10) *
       (amp14m10 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 10) =
    c / 68719476736 * mode14m10 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 14 10 4 rfl,
    radial14m10_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave10_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode14m10, axisA, axisB]
  ring

def mode14m12 (A B P Q : ℝ) :=
  radial14m12 A P * wave12 (azX B P) (azW A P Q)

theorem mode14m12_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^14 * (√((1-t)/2))^12) *
       (amp14m12 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 12) =
    c / 34359738368 * mode14m12 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 14 12 2 rfl,
    radial14m12_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave12_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode14m12, axisA, axisB]
  ring

def mode14m14 (A B P Q : ℝ) :=
  radial14m14 A P * wave14 (azX B P) (azW A P Q)

theorem mode14m14_eq (c t r s : ℝ) (ht : -1 < t) (ht' : t < 1) :
    (c * (√((1+t)/2))^14 * (√((1-t)/2))^14) *
       (amp14m14 ((r+s)/√(2+2*t)) * radial ((r+s)/√(2+2*t)) ((r-s)/√(2-2*t)) 14) =
    c / 34359738368 * mode14m14 (axisA r s) (axisB r s) (1+t) (1-t) := by
  rw [show 2+2*t = 2*(1+t) by ring,show 2-2*t = 2*(1-t) by ring,
    sqrt_coord (by linarith : 0 < 1+t), sqrt_coord (by linarith : 0 < 1-t)]
  rw [regroup 14 14 0 rfl,
    radial14m14_eq _ _ (root_pos (by linarith : 0 < 1+t)),
    wave14_eq _ _ _ _ (root_pos (by linarith : 0 < 1+t)) (root_pos (by linarith : 0 < 1-t)),
    twiceRoot (by linarith : 0 < 1+t), twiceRoot (by linarith : 0 < 1-t),
    mode14m14, axisA, axisB]
  ring

end T22.Force
