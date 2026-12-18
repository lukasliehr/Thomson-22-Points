import T22.RefSignedCovered10
import T22.RefSignedPairs10

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports10 : SoundPatches patches10 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 14061004253) (consSound (common_support Strong.Model.accurate true 890681916422) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 11345186220) (consSound (common_support Strong.Model.accurate true 632571482305036118) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 12431116950) (consSound (common_support Strong.Model.accurate true 924673587428249487) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 14597819287) (consSound (common_support Strong.Model.accurate true 112381083099) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 10913420605) (consSound (common_support Strong.Model.accurate true 790877212968003849) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 11743883762) (consSound (common_support Strong.Model.accurate true 65663044565834721) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 5336784897) (consSound (common_support Strong.Model.accurate true 59978769222935065) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 13742413600) (consSound (common_support Strong.Model.accurate true 117723386783918848) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 20500677113) (consSound (common_support Strong.Model.accurate true 367000502381846265) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 16303555238) (consSound (common_support Strong.Model.accurate true 763123928093163171) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 7288980168) (consSound (common_support Strong.Model.accurate true 667475822905006516) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 10292125286) (consSound (common_support Strong.Model.accurate true 22862129264) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 6310555807) (consSound (common_support Strong.Model.accurate true 965219322665564865) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 5780170361) (consSound (common_support Strong.Model.accurate true 748209396922448888) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 668561493066674390) (consSound (common_support Strong.Model.accurate true 5447193881) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 5964023858) (consSound (common_support Strong.Model.accurate true 399216213107799948) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 13444365359) (consSound (common_support Strong.Model.accurate true 1181544009864138437) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 10312745035) (consSound (common_support Strong.Model.accurate true 954867327675421759) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 38444231098) (consSound (common_support Strong.Model.accurate true 7506481477) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 17202535983) (consSound (common_support Strong.Model.accurate true 46370354986) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 5747254712) (consSound (common_support Strong.Model.accurate true 504255133283989647) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 11681769176) (consSound (common_support Strong.Model.accurate true 507742983898212620) nilSound))

theorem verifiedSigned10 : signed10.CheckedRoutes patches10 entry10 :=
  ⟨signed10_rows,signed10_total,signedCosts10,signedSym10,signed10_pairs,supports10,
    by decide,by decide,allSigned10,signedLinks10⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support10 : ∀ Y, State Y (strong.row 10) → Price.Compatible Y (strong.row 10) →
    Full Y (strong.row 10) → Packed.Bern.Nonedges Y (strong.row 10) →
    Strong.Angles (strong.row 10) Y → ceiling < energy Y :=
  by rw [← signed10_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned10

end T22.Census
