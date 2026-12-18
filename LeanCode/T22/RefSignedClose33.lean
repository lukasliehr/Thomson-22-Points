import T22.RefSignedCovered33
import T22.RefSignedPairs33
import T22.LocalPatch

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports33 : SoundPatches patches33 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 4656017546012) (consSound (common_support Strong.Model.accurate true 923727831231624483) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 8650534518956) (consSound (spec4f23c11a7a04_sound 1090656280336333062) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 5925942213703) (consSound (spec407cf2a81876_sound 1441198876535710528) nilSound))
    · exact (consSound (spec819275f4b8af_sound 49322833479874) (consSound (common_support Strong.Model.accurate true 19895428507191) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 5925942213703) (consSound (spec407cf2a81876_sound 1441198876535710528) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 8650534518956) (consSound (spec4f23c11a7a04_sound 1090656280336333062) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 23427446852023) (consSound (specf22951df6bdf_sound 1489243343670138552) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 14672982201830) (consSound (common_support Strong.Model.accurate true 923450584485704754) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 11037122084736) (consSound (spec9bbfab9cc690_sound 1893391422934824001) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 19954274264175) (consSound (spece6720cf0aa3b_sound 1547963678038026915) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 13338424649006) (consSound (spec0fcfc6fe65a0_sound 1406006163668378341) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 19954274264175) (consSound (spece6720cf0aa3b_sound 1547963678038026915) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 11037122084736) (consSound (spec9bbfab9cc690_sound 1893391422934824001) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 14672982201830) (consSound (common_support Strong.Model.accurate true 923450584485704754) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 23427446852023) (consSound (specf22951df6bdf_sound 1489243343670138552) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 8650534518956) (consSound (spec4f23c11a7a04_sound 1090656280336333062) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 5925942213703) (consSound (spec407cf2a81876_sound 1441198876535710528) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 13338424649006) (consSound (spec0fcfc6fe65a0_sound 1406006163668378341) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 5925942213703) (consSound (spec407cf2a81876_sound 1441198876535710528) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 8650534518956) (consSound (spec4f23c11a7a04_sound 1090656280336333062) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 4656017546012) (consSound (common_support Strong.Model.accurate true 923727831231624483) nilSound))
    · exact (consSound (spec819275f4b8af_sound 49322833479874) (consSound (common_support Strong.Model.accurate true 19895428507191) nilSound))

theorem verifiedSigned33 : signed33.CheckedRoutes patches33 entry33 :=
  ⟨signed33_rows,signed33_total,signedCosts33,signedSym33,signed33_pairs,supports33,
    by decide,by decide,allSigned33,signedLinks33⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support33 : ∀ Y, State Y (strong.row 33) → Price.Compatible Y (strong.row 33) →
    Full Y (strong.row 33) → Packed.Bern.Nonedges Y (strong.row 33) →
    Strong.Angles (strong.row 33) Y → ceiling < energy Y :=
  by rw [← signed33_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned33

end T22.Census
