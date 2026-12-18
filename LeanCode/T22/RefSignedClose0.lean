import T22.RefSignedCovered0
import T22.RefSignedPairs0
import T22.LocalPatch

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports0 : SoundPatches patches0 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 104941020355926) (consSound (common_support Strong.Model.accurate true 493880958945932631) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 104941020355926) (consSound (common_support Strong.Model.accurate true 493880958945932631) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 117259998377264) (consSound (specde8d720bc01c_sound 1516329846838551828) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 101480874943590) (consSound (specc18a56e2249c_sound 1491896874195158915) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 188431734263182) (consSound (spec5d31fa90655a_sound 1030943282834398201) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 117259998377264) (consSound (specde8d720bc01c_sound 1516329846838551828) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 101480874943590) (consSound (specc18a56e2249c_sound 1491896874195158915) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 188431734263182) (consSound (spec5d31fa90655a_sound 1030943282834398201) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 145745063939155) (consSound (specfc2957470d6a_sound 1382613599113484219) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 98455875251533) (consSound (common_support Strong.Model.accurate true 97558155918747696) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 84713561351936) (consSound (common_support Strong.Model.accurate true 99734417111754756) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 101225050558824) (consSound (spec9c4adf7ae138_sound 1570533102922612153) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 145745063939155) (consSound (specfc2957470d6a_sound 1382613599113484219) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 98455875251533) (consSound (common_support Strong.Model.accurate true 97558155918747696) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 84713561351936) (consSound (common_support Strong.Model.accurate true 99734417111754756) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 101225050558824) (consSound (spec9c4adf7ae138_sound 1570533102922612153) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 74625177260270) (consSound (common_support Strong.Model.accurate true 51768498658633627) nilSound))
    · exact (consSound (specadcfc5d91c8d_sound 333313297598509932) (consSound (common_support Strong.Model.accurate true 360628674440563) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 82187923093673) (consSound (specd06e6ed74173_sound 1047585412844250205) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 74625177260270) (consSound (common_support Strong.Model.accurate true 51768498658633627) nilSound))
    · exact (consSound (specadcfc5d91c8d_sound 333313297598509932) (consSound (common_support Strong.Model.accurate true 360628674440563) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 82187923093673) (consSound (specd06e6ed74173_sound 1047585412844250205) nilSound))

theorem verifiedSigned0 : signed0.CheckedRoutes patches0 entry0 :=
  ⟨signed0_rows,signed0_total,signedCosts0,signedSym0,signed0_pairs,supports0,
    by decide,by decide,allSigned0,signedLinks0⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support0 : ∀ Y, State Y (strong.row 0) → Price.Compatible Y (strong.row 0) →
    Full Y (strong.row 0) → Packed.Bern.Nonedges Y (strong.row 0) →
    Strong.Angles (strong.row 0) Y → ceiling < energy Y :=
  by rw [← signed0_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned0

end T22.Census
