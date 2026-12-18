import T22.RefSignedCovered14
import T22.RefSignedPairs14
import T22.LocalPatch

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports14 : SoundPatches patches14 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 144012744222630) (consSound (common_support Strong.Model.accurate true 656371145230769646) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 93236801183230) (consSound (spec0e7943536eba_sound 1494358834664499360) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 166135275111469) (consSound (spec6c3ab7e03214_sound 1832747252216661746) nilSound))
    · exact (consSound (specd5a5e3d7300f_sound 457280624884541) (consSound (common_support Strong.Model.accurate true 176991295851889596) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 166135275111469) (consSound (spec6c3ab7e03214_sound 1832747252216661746) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 93236801183230) (consSound (spec0e7943536eba_sound 1494358834664499360) nilSound))
    · exact (consSound (specf318e61ebda2_sound 1660113893813905) (consSound (common_support Strong.Model.accurate true 4115923743873309) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 93236801183230) (consSound (spec0e7943536eba_sound 1494358834664499360) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 268848102405990) (consSound (spec06191f76e02f_sound 1837522500916290772) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 279829089985770) (consSound (spec922a29296b1a_sound 2112107635618370870) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 93359909207160) (consSound (common_support Strong.Model.accurate true 943955246173736562) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 93359909207160) (consSound (common_support Strong.Model.accurate true 943955246173736562) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 279829089985770) (consSound (spec922a29296b1a_sound 2112107635618370870) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 268848102405990) (consSound (spec06191f76e02f_sound 1837522500916290772) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 93236801183230) (consSound (spec0e7943536eba_sound 1494358834664499360) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 144012744222630) (consSound (common_support Strong.Model.accurate true 656371145230769646) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 166135275111469) (consSound (spec6c3ab7e03214_sound 1832747252216661746) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 93359909207160) (consSound (common_support Strong.Model.accurate true 943955246173736562) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 381125469015560) (consSound (specde3c5ed946b3_sound 1722108987041598192) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 93359909207160) (consSound (common_support Strong.Model.accurate true 943955246173736562) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 166135275111469) (consSound (spec6c3ab7e03214_sound 1832747252216661746) nilSound))
    · exact (consSound (specd5a5e3d7300f_sound 457280624884541) (consSound (common_support Strong.Model.accurate true 176991295851889596) nilSound))

theorem verifiedSigned14 : signed14.CheckedRoutes patches14 entry14 :=
  ⟨signed14_rows,signed14_total,signedCosts14,signedSym14,signed14_pairs,supports14,
    by decide,by decide,allSigned14,signedLinks14⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support14 : ∀ Y, State Y (strong.row 14) → Price.Compatible Y (strong.row 14) →
    Full Y (strong.row 14) → Packed.Bern.Nonedges Y (strong.row 14) →
    Strong.Angles (strong.row 14) Y → ceiling < energy Y :=
  by rw [← signed14_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned14

end T22.Census
