import T22.LocalStrongCarry
import T22.LocalStrongForest
import T22.Streams
import T22.LocalStrongAngles
import T22.LocalStrongPass1
import T22.LocalStrongPass4
import T22.LocalStrongPass5
import T22.LocalStrongPass6
import T22.LocalStrongPass7
import T22.LocalStrongPass8
import T22.LocalStrongPass9
import T22.LocalStrongPass12
import T22.LocalStrongPass13
import T22.LocalStrongPass15
import T22.LocalStrongPass16
import T22.LocalStrongPass17
import T22.LocalStrongPass18
import T22.LocalStrongPass19
import T22.LocalStrongPass20
import T22.LocalStrongPass21
import T22.LocalStrongPass22
import T22.LocalStrongPass23
import T22.LocalStrongPass24
import T22.LocalStrongPass25
import T22.LocalStrongPass27
import T22.LocalStrongPass29
import T22.LocalStrongPass30
import T22.LocalStrongPass31
import T22.LocalStrongPass34
import T22.LocalStrongPass35
import T22.LocalStrongPass36
import T22.LocalStrongPass37
import T22.LocalStrongPass38
import T22.LocalStrongPass39
import T22.LocalStrongPass40
import T22.LocalStrongPass42
import T22.LocalStrongPass43
import T22.LocalStrongPass44
import T22.LocalStrongPass46
import T22.LocalStrongPass47
import T22.LocalStrongPass48
import T22.LocalStrongPass49
import T22.LocalStrongPass50
import T22.LocalStrongPass51
import T22.LocalStrongPass52
import T22.LocalStrongPass55
import T22.LocalStrongPass56
import T22.LocalStrongPass57
import T22.LocalStrongPass58
import T22.LocalStrongPass59
import T22.LocalStrongPass60
import T22.LocalStrongPass61

/-! All 62 roots in the original graph6 stream. Every unhandled index
is isolated for the three-point and final four-point comparisons. -/
namespace T22.Strong
open Census Packed
noncomputable section

def pending : List ℕ := [0,2,3,10,11,14,26,28,32,33,41,45,53,54]

set_option maxHeartbeats 4000000 in
theorem passes (i : ℕ) (hi : i < 62) :
    (forest i).elim (i ∈ pending) (Checked (strong.row i)) := by
  interval_cases i
  · exact (by decide +kernel : 0 ∈ pending)
  · exact pass1
  · exact (by decide +kernel : 2 ∈ pending)
  · exact (by decide +kernel : 3 ∈ pending)
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact (by decide +kernel : 10 ∈ pending)
  · exact (by decide +kernel : 11 ∈ pending)
  · exact pass12
  · exact pass13
  · exact (by decide +kernel : 14 ∈ pending)
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact (by decide +kernel : 26 ∈ pending)
  · exact pass27
  · exact (by decide +kernel : 28 ∈ pending)
  · exact pass29
  · exact pass30
  · exact pass31
  · exact (by decide +kernel : 32 ∈ pending)
  · exact (by decide +kernel : 33 ∈ pending)
  · exact pass34
  · exact pass35
  · exact pass36
  · exact pass37
  · exact pass38
  · exact pass39
  · exact pass40
  · exact (by decide +kernel : 41 ∈ pending)
  · exact pass42
  · exact pass43
  · exact pass44
  · exact (by decide +kernel : 45 ∈ pending)
  · exact pass46
  · exact pass47
  · exact pass48
  · exact pass49
  · exact pass50
  · exact pass51
  · exact pass52
  · exact (by decide +kernel : 53 ∈ pending)
  · exact (by decide +kernel : 54 ∈ pending)
  · exact pass55
  · exact pass56
  · exact pass57
  · exact pass58
  · exact pass59
  · exact pass60
  · exact pass61

/-- The remaining local arithmetic hypotheses for the strong branch. -/
structure Inputs : Prop where
  cubes : ∀ i, i < 62 → ∀ t, forest i = some t → t.Cubes (strong.row i)
  rest : ∀ i ∈ pending, ∀ Y, State Y (strong.row i) → Price.Compatible Y (strong.row i) →
    Full Y (strong.row i) → Bern.Nonedges Y (strong.row i) → Angles (strong.row i) Y →
    185.28753615 < energy Y

theorem strong_sound (h : Inputs) (tests : ∀ Y : Config, Drawing.Tests Y) :
    ∀ Y q, State Y q → Price.Compatible Y q → Full Y q → strong.has q → ceiling < energy Y :=
  fun Y q hs hp hf hrow =>
    have hv := tests Y hs.minimal.1 (stationary_of_minimizes hs.minimal) hs.bound
    have hn := hs.nonedges hf hv.crossing
    have ha := Polar.angle_sum hs hf hv
    let ⟨i,hi,he⟩ := hrow
    have hg := passes i hi
    have ho := forest_ok i hi
    by
      subst q
      cases ht : forest i with
      | none =>
        rw [ht] at hg
        exact h.rest i hg Y hs hp hf hn ha
      | some t =>
        rw [ht] at hg ho
        exact Checked.excludes hg hs hp hf ha hn ho (h.cubes i hi t ht)

end
end T22.Strong
