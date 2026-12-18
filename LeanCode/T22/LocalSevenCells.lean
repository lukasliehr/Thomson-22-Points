import T22.LocalSevenPilot

/-! Kernel replay of 512 ordinary and twice 864 inserted cells,
including the scalar coefficient bounds for the homogeneous lifts. -/
namespace T22.Seven
set_option maxHeartbeats 60000000
set_option maxRecDepth 70000
set_option Elab.async false
theorem band_ok {w r : Bool} {i : ℕ} (h : i < T22.Price.Chart.Fit.count w r) :
    band w r i := by
  cases w <;> cases r <;> norm_num [Price.Chart.Fit.count] at h
  all_goals interval_cases i <;> decide +kernel

theorem legalHn : legal Data.Hn = true := by decide +kernel
theorem n1 : row false false Data.Hn 1 = true := by decide +kernel
theorem n2 : row false false Data.Hn 2 = true := by decide +kernel
theorem n3 : row false false Data.Hn 3 = true := by decide +kernel
theorem n4 : row false false Data.Hn 4 = true := by decide +kernel
theorem n5 : row false false Data.Hn 5 = true := by decide +kernel
theorem n6 : row false false Data.Hn 6 = true := by decide +kernel
theorem n7 : row false false Data.Hn 7 = true := by decide +kernel
theorem allHn (i : ℕ) (hi : i < 8) : row false false Data.Hn i = true := by
  interval_cases i
  · exact n0
  · exact n1
  · exact n2
  · exact n3
  · exact n4
  · exact n5
  · exact n6
  · exact n7

theorem legalHr : legal Data.Hr = true := by decide +kernel
theorem r1 : row false true Data.Hr 1 = true := by decide +kernel
theorem r2 : row false true Data.Hr 2 = true := by decide +kernel
theorem r3 : row false true Data.Hr 3 = true := by decide +kernel
theorem r4 : row false true Data.Hr 4 = true := by decide +kernel
theorem r5 : row false true Data.Hr 5 = true := by decide +kernel
theorem allHr (i : ℕ) (hi : i < 6) : row false true Data.Hr i = true := by
  interval_cases i
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5

theorem legalHw : legal Data.Hw = true := by decide +kernel
theorem w1 : row true true Data.Hw 1 = true := by decide +kernel
theorem w2 : row true true Data.Hw 2 = true := by decide +kernel
theorem w3 : row true true Data.Hw 3 = true := by decide +kernel
theorem w4 : row true true Data.Hw 4 = true := by decide +kernel
theorem w5 : row true true Data.Hw 5 = true := by decide +kernel
theorem allHw (i : ℕ) (hi : i < 6) : row true true Data.Hw i = true := by
  interval_cases i
  · exact w0
  · exact w1
  · exact w2
  · exact w3
  · exact w4
  · exact w5

end T22.Seven
