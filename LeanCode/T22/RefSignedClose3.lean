import T22.RefSignedCovered3
import T22.RefSignedPairs3

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports3 : SoundPatches patches3 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 61881584964461) (consSound (common_support Strong.Model.accurate true 78372112089790) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 26563893970246) (consSound (common_support Strong.Model.accurate true 872557671053802086) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 35310109593367) (consSound (common_support Strong.Model.accurate true 1177062172819284541) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 91938303497631) (consSound (common_support Strong.Model.accurate true 65231572086727) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 27268782938158) (consSound (common_support Strong.Model.accurate true 729763133655642550) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 33205121824956) (consSound (common_support Strong.Model.accurate true 209115559613068) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 48366908981165) (consSound (common_support Strong.Model.accurate true 50605129427933001) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 48366908981165) (consSound (common_support Strong.Model.accurate true 50605129427933001) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 32775796059372) (consSound (common_support Strong.Model.accurate true 1140267742822741752) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 50124262706014) (consSound (common_support Strong.Model.accurate true 786567852955500466) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 49381326663186) (consSound (common_support Strong.Model.accurate true 367827597392758304) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 37767483159785) (consSound (common_support Strong.Model.accurate true 934084854795444600) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 50124262706014) (consSound (common_support Strong.Model.accurate true 786567852955500466) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 32775796059372) (consSound (common_support Strong.Model.accurate true 1140267742822741752) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 26563893970246) (consSound (common_support Strong.Model.accurate true 872557671053802086) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 33205121824956) (consSound (common_support Strong.Model.accurate true 209115559613068) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 27268782938158) (consSound (common_support Strong.Model.accurate true 729763133655642550) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 37767483159785) (consSound (common_support Strong.Model.accurate true 934084854795444600) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 49381326663186) (consSound (common_support Strong.Model.accurate true 367827597392758304) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 35310109593367) (consSound (common_support Strong.Model.accurate true 1177062172819284541) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 61881584964461) (consSound (common_support Strong.Model.accurate true 78372112089790) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 91938303497631) (consSound (common_support Strong.Model.accurate true 65231572086727) nilSound))

theorem verifiedSigned3 : signed3.CheckedRoutes patches3 entry3 :=
  ⟨signed3_rows,signed3_total,signedCosts3,signedSym3,signed3_pairs,supports3,
    by decide,by decide,allSigned3,signedLinks3⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support3 : ∀ Y, State Y (strong.row 3) → Price.Compatible Y (strong.row 3) →
    Full Y (strong.row 3) → Packed.Bern.Nonedges Y (strong.row 3) →
    Strong.Angles (strong.row 3) Y → ceiling < energy Y :=
  by rw [← signed3_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned3

end T22.Census
