import T22.RefSignedCovered54
import T22.RefSignedPairs54

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports54 : SoundPatches patches54 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 8432731384946) (consSound (common_support Strong.Model.accurate true 1183551665573872004) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 11816892641113) (consSound (common_support Strong.Model.accurate true 154833007716747449) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 7117161196017) (consSound (common_support Strong.Model.accurate true 836060016012170359) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 16474134414627) (consSound (common_support Strong.Model.accurate true 672687866146502607) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 13635510994320) (consSound (common_support Strong.Model.accurate true 1143281111652797463) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 11550724045139) (consSound (common_support Strong.Model.accurate true 585592558092748002) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 8317782976713) (consSound (common_support Strong.Model.accurate true 714673534903289267) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 608364465662777879) (consSound (common_support Strong.Model.accurate true 13185110119348) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 11949046181727) (consSound (common_support Strong.Model.accurate true 607675667313284) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 7213766160031) (consSound (common_support Strong.Model.accurate true 946095709700698693) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 18086074343759) (consSound (common_support Strong.Model.accurate true 210540764535524331) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 10132152915048) (consSound (common_support Strong.Model.accurate true 686177767139337421) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 65472611534205) (consSound (common_support Strong.Model.accurate true 13793402210001) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 16309182613606) (consSound (common_support Strong.Model.accurate true 2947533536733675) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 7602539172296) (consSound (common_support Strong.Model.accurate true 700181943859492336) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 283290406204699953) (consSound (common_support Strong.Model.accurate true 10587536498743) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 9530882352722) (consSound (common_support Strong.Model.accurate true 1052111000615780564) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 8388366342296) (consSound (common_support Strong.Model.accurate true 1013201577952411223) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 20335209982905) (consSound (common_support Strong.Model.accurate true 482990659054395) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 11243708496536) (consSound (common_support Strong.Model.accurate true 106764180546398) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 7332213508162) (consSound (common_support Strong.Model.accurate true 732369684137507990) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 8908482743008) (consSound (common_support Strong.Model.accurate true 370389668650207991) nilSound))

theorem verifiedSigned54 : signed54.CheckedRoutes patches54 entry54 :=
  ⟨signed54_rows,signed54_total,signedCosts54,signedSym54,signed54_pairs,supports54,
    by decide,by decide,allSigned54,signedLinks54⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support54 : ∀ Y, State Y (strong.row 54) → Price.Compatible Y (strong.row 54) →
    Full Y (strong.row 54) → Packed.Bern.Nonedges Y (strong.row 54) →
    Strong.Angles (strong.row 54) Y → ceiling < energy Y :=
  by rw [← signed54_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned54

end T22.Census
