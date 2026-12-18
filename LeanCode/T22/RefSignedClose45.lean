import T22.RefSignedCovered45
import T22.RefSignedPairs45

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports45 : SoundPatches patches45 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 94019993937820) (consSound (common_support Strong.Model.accurate true 1221231453206799) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 215976499651424) (consSound (common_support Strong.Model.accurate true 188049286182815) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 66197895080103) (consSound (common_support Strong.Model.accurate true 1333724273369055526) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 66262213526858) (consSound (common_support Strong.Model.accurate true 2510330816428497) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 167007833237625) (consSound (common_support Strong.Model.accurate true 6888657423481086) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 76471066677529) (consSound (common_support Strong.Model.accurate true 604475397738737630) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 227242114968128) (consSound (common_support Strong.Model.accurate true 903660207229644550) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 215976499651424) (consSound (common_support Strong.Model.accurate true 188049286182815) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 94019993937820) (consSound (common_support Strong.Model.accurate true 1221231453206799) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 66262213526858) (consSound (common_support Strong.Model.accurate true 2510330816428497) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 716657230658849025) (consSound (common_support Strong.Model.accurate true 110730959758684) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 174480587379085) (consSound (common_support Strong.Model.accurate true 231681666416498624) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 143320064170233) (consSound (common_support Strong.Model.accurate true 44930875048127406) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 88832567678639) (consSound (common_support Strong.Model.accurate true 652143008147560860) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 145415212384395) (consSound (common_support Strong.Model.accurate true 178987266754658359) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 145415212384395) (consSound (common_support Strong.Model.accurate true 178987266754658359) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 76471066677529) (consSound (common_support Strong.Model.accurate true 604475397738737630) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 167007833237625) (consSound (common_support Strong.Model.accurate true 6888657423481086) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 143320064170233) (consSound (common_support Strong.Model.accurate true 44930875048127406) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 191987144430611) (consSound (common_support Strong.Model.accurate true 782140289856814584) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 331821621744712) (consSound (common_support Strong.Model.accurate true 245816128771966814) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 88832567678639) (consSound (common_support Strong.Model.accurate true 652143008147560860) nilSound))

theorem verifiedSigned45 : signed45.CheckedRoutes patches45 entry45 :=
  ⟨signed45_rows,signed45_total,signedCosts45,signedSym45,signed45_pairs,supports45,
    by decide,by decide,allSigned45,signedLinks45⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support45 : ∀ Y, State Y (strong.row 45) → Price.Compatible Y (strong.row 45) →
    Full Y (strong.row 45) → Packed.Bern.Nonedges Y (strong.row 45) →
    Strong.Angles (strong.row 45) Y → ceiling < energy Y :=
  by rw [← signed45_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned45

end T22.Census
