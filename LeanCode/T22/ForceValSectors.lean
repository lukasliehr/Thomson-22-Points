import T22.ForceValLink
import T22.ForceValSeven

/-! Degree-seven vertices have at least six triangular sectors. -/
noncomputable section
namespace T22.Force
open ForceVal Drawing DrawingCounts

theorem six_sectors {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) {m f : ℕ} {M : Map (Fin m) (Fin f)}
    (h : Contacts Y M) (fac : Facial Y M) (i : Drawing.Label)
    (hd : h.atlas.degree i = 7) : 6 ≤ (h.atlas.sectors i).card :=
  let A := neighbors Y i
  let he := ForceVal.conj Y (order i A)
  have ha' := admissible_congruent he ha
  have hc' := cap_sorted (Y := Y) (fun j k e => (T22.Force.cap ha hs hu j k e).le) i A
  have hn := (h.atlas_degree i).symm.trans hd
  have hb : 6 ≤ (links (sortY Y i A)).card :=
    le_of_not_gt fun lt =>
      have hi := seven.energy_le (sortY Y i A) seven_valid Data.seven_balance ha'
        (stationarity hs (order i A)) (pole_region ha' hc' (ordered_threshold hn))
        (nonpositive (Nat.le_of_lt_succ lt)) hc'
      have hl := seven_score.trans_le (hi.trans_eq (energy_congruent he))
      by linarith only [hl,hu]
  hb.trans (to_sectors h fac hn)

end T22.Force
#print axioms T22.Force.six_sectors
