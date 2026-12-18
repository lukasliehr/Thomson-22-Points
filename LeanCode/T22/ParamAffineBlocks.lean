import T22.ParamAffinePilot

/-! Complete interval coverage. Each comparison is an exact integer
test against the original 216-term column. -/
namespace T22.Price.Chart.Affine
open CAP CAP.Enum
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false

def RangeOk (w : Bool) (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → all w n = true

theorem accept {w : Bool} {lo hi : ℕ} (h : block w lo (hi-lo) = true) :
    RangeOk w lo hi := by
  intro n hn ht
  have he := (allBelow_iff _ _).mp h (n-lo) (by omega)
  simpa only [Nat.add_eq,Nat.add_sub_of_le hn] using he

theorem combine {w : Bool} {lo mid hi : ℕ} (a : RangeOk w lo mid) (b : RangeOk w mid hi) :
    RangeOk w lo hi :=
  fun n hn ht => (lt_or_ge n mid).elim (a n hn) fun h => b n h ht

theorem checked_s0 : RangeOk false 0 64 :=
  accept strong_0

theorem checked_s64 : RangeOk false 64 128 :=
  accept (by decide +kernel)

theorem checked_s128 : RangeOk false 128 192 :=
  accept (by decide +kernel)

theorem checked_s192 : RangeOk false 192 256 :=
  accept (by decide +kernel)

theorem checked_s256 : RangeOk false 256 320 :=
  accept (by decide +kernel)

theorem checked_s320 : RangeOk false 320 384 :=
  accept (by decide +kernel)

theorem checked_s384 : RangeOk false 384 448 :=
  accept (by decide +kernel)

theorem checked_s448 : RangeOk false 448 512 :=
  accept (by decide +kernel)

theorem total_false : RangeOk false 0 512 :=
  (combine (combine (combine (combine (combine (combine (combine checked_s0 checked_s64) checked_s128) checked_s192) checked_s256) checked_s320) checked_s384) checked_s448)

theorem checked_w0 : RangeOk true 0 64 :=
  accept (by decide +kernel)

theorem checked_w64 : RangeOk true 64 128 :=
  accept (by decide +kernel)

theorem checked_w128 : RangeOk true 128 192 :=
  accept (by decide +kernel)

theorem checked_w192 : RangeOk true 192 256 :=
  accept (by decide +kernel)

theorem checked_w256 : RangeOk true 256 320 :=
  accept (by decide +kernel)

theorem checked_w320 : RangeOk true 320 384 :=
  accept (by decide +kernel)

theorem checked_w384 : RangeOk true 384 448 :=
  accept (by decide +kernel)

theorem checked_w448 : RangeOk true 448 512 :=
  accept (by decide +kernel)

theorem checked_w512 : RangeOk true 512 576 :=
  accept (by decide +kernel)

theorem checked_w576 : RangeOk true 576 640 :=
  accept (by decide +kernel)

theorem checked_w640 : RangeOk true 640 704 :=
  accept (by decide +kernel)

theorem checked_w704 : RangeOk true 704 768 :=
  accept (by decide +kernel)

theorem checked_w768 : RangeOk true 768 832 :=
  accept (by decide +kernel)

theorem checked_w832 : RangeOk true 832 864 :=
  accept (by decide +kernel)

theorem total_true : RangeOk true 0 864 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine checked_w0 checked_w64) checked_w128) checked_w192) checked_w256) checked_w320) checked_w384) checked_w448) checked_w512) checked_w576) checked_w640) checked_w704) checked_w768) checked_w832)

theorem accepted {w : Bool} {n : ℕ} (hn : n < count w) (r : Fin 12) : test w n r = true := by
  have h : all w n = true := by
    cases w
    · exact total_false n (Nat.zero_le _) hn
    · exact total_true n (Nat.zero_le _) hn
  simpa only [Nat.mod_eq_of_lt r.isLt] using (allBelow_iff _ _).mp h r.val r.isLt

end T22.Price.Chart.Affine
#print axioms T22.Price.Chart.Affine.accepted
