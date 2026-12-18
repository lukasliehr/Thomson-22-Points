import T22.SiteBank

noncomputable section
namespace T22.Site
open Rank.Scalar
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000

def All (a b : ℕ) :=
    span (fun i => span (fun j =>
      span (fun c => Valid ⟨0,i,j,c⟩ a b) 0 (i+5) ∧ Valid ⟨1,i,j,2⟩ a b)
      i (7-i)) 0 7

theorem resolve (a b : ℕ) (rows : All a b) {v : Kind} (hv : v.valid) : Valid v a b :=
  match v, hv with
  | ⟨e,i,j,c⟩, ⟨hij,hj,hcase⟩ =>
    have hj' : j ≤ 6 := hj
    have hi : i ≤ 6 := hij.trans hj
    have h := ((span.get (i := i) rows (by omega) (by omega)))
    have h' := span.get (i := j) h hij (by omega)
    hcase.elim
      (fun hh => by
        obtain ⟨rfl,hc⟩ := hh
        have hc' : c ≤ i+4 := hc
        exact span.get (i := c) h'.1 (by omega) (by omega))
      (fun hh => by
        obtain ⟨rfl,rfl⟩ := hh
        exact h'.2)

end T22.Site
