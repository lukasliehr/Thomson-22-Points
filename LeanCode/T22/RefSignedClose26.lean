import T22.RefSignedCovered26
import T22.RefSignedPairs26

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports26 : SoundPatches patches26 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 30520658738628) (consSound (common_support Strong.Model.accurate true 631035860451207728) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 58047126581135) (consSound (common_support Strong.Model.accurate true 900312319356336890) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 88980236589418) (consSound (common_support Strong.Model.accurate true 1365679402368371) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 727403165801933205) (consSound (common_support Strong.Model.accurate true 47037756557547) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 37872875708694) (consSound (common_support Strong.Model.accurate true 922942610814531) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 30499073766882) (consSound (common_support Strong.Model.accurate true 760736329005605584) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 51593236799696) (consSound (common_support Strong.Model.accurate true 357951435220117118) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 109263940679125) (consSound (common_support Strong.Model.accurate true 971102979616442424) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 51593236799696) (consSound (common_support Strong.Model.accurate true 357951435220117118) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 30520658738628) (consSound (common_support Strong.Model.accurate true 631035860451207728) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 727403165801933205) (consSound (common_support Strong.Model.accurate true 47037756557547) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 67199022516915) (consSound (common_support Strong.Model.accurate true 884842546072145522) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 28376934655406) (consSound (common_support Strong.Model.accurate true 873039171027589356) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 67180595064692) (consSound (common_support Strong.Model.accurate true 809487980388524) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 70769780508600) (consSound (common_support Strong.Model.accurate true 44286413850786545) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 91656484386310) (consSound (common_support Strong.Model.accurate true 472019266996233450) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 70769780508600) (consSound (common_support Strong.Model.accurate true 44286413850786545) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 30499073766882) (consSound (common_support Strong.Model.accurate true 760736329005605584) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 37872875708694) (consSound (common_support Strong.Model.accurate true 922942610814531) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 28376934655406) (consSound (common_support Strong.Model.accurate true 873039171027589356) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 4082753338688749) (consSound (common_support Strong.Model.accurate true 203509727366069) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 67180595064692) (consSound (common_support Strong.Model.accurate true 809487980388524) nilSound))

theorem verifiedSigned26 : signed26.CheckedRoutes patches26 entry26 :=
  ⟨signed26_rows,signed26_total,signedCosts26,signedSym26,signed26_pairs,supports26,
    by decide,by decide,allSigned26,signedLinks26⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support26 : ∀ Y, State Y (strong.row 26) → Price.Compatible Y (strong.row 26) →
    Full Y (strong.row 26) → Packed.Bern.Nonedges Y (strong.row 26) →
    Strong.Angles (strong.row 26) Y → ceiling < energy Y :=
  by rw [← signed26_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned26

end T22.Census
