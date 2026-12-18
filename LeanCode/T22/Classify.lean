import T22.Inputs

/-! Bind the verified stages to the hypotheses of the analytic proof. -/
noncomputable section
namespace T22.Census
/-- Every field used in the classification has a kernel-checked proof. -/
theorem verified : Certificates where
  contacts := contact_tests
  contactCount := Drawing.three_contact
  degreeCap := Drawing.degree7
  degreeCount := Drawing.mesh_extremes
  inserted := Pregraph.at_most_five
  census := Split.Strict.complete.finish
  first := Sweep.first
  second := Compact.second
  direct := Price.Subset.consolidate
  marked := Moment.Marked.all_solved
  weakBounds := Price.Chart.Cap.completed
  allContact := thin_reduction
  forest := Strong.Ordinary.forest
  exception := sieve47
  strong := Strong.signed.toInputs contact_tests
  comparison := Reference.penalty_claim

#print axioms verified
end T22.Census
