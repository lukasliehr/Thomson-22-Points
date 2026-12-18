import T22.RefSignedCovered41
import T22.RefSignedPairs41
import T22.LocalPatch

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports41 : SoundPatches patches41 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 146674730354340) (consSound (spece2d447c75e79_sound 1652154074038733720) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 124421756895860) (consSound (specc007ee6574b0_sound 1927484961542965577) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 124421756895860) (consSound (specc007ee6574b0_sound 1927484961542965577) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 37661044498768) (consSound (common_support Strong.Model.accurate true 810789856901847418) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 79321411306046) (consSound (spec61c5d7ddf272_sound 1194068586337612244) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 79321411306046) (consSound (spec61c5d7ddf272_sound 1194068586337612244) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 37661044498768) (consSound (common_support Strong.Model.accurate true 810789856901847418) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 58793338194823) (consSound (common_support Strong.Model.accurate true 626572863812145637) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 37661044498768) (consSound (common_support Strong.Model.accurate true 810789856901847418) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 146674730354340) (consSound (spece2d447c75e79_sound 1652154074038733720) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 37661044498768) (consSound (common_support Strong.Model.accurate true 810789856901847418) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 58793338194823) (consSound (common_support Strong.Model.accurate true 626572863812145637) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 75127337897352) (consSound (spec8d5ba96c89a6_sound 1793248209242211102) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 100852215245307) (consSound (specb9919a1bf2f5_sound 2339049444387307503) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 75127337897352) (consSound (spec8d5ba96c89a6_sound 1793248209242211102) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 75127337897352) (consSound (spec8d5ba96c89a6_sound 1793248209242211102) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 79321411306046) (consSound (spec61c5d7ddf272_sound 1194068586337612244) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 79321411306046) (consSound (spec61c5d7ddf272_sound 1194068586337612244) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 75127337897352) (consSound (spec8d5ba96c89a6_sound 1793248209242211102) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 237481586777275) (consSound (specca0409761d4d_sound 2098713789717541815) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 237481586777275) (consSound (specca0409761d4d_sound 2098713789717541815) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 100852215245307) (consSound (specb9919a1bf2f5_sound 2339049444387307503) nilSound))

theorem verifiedSigned41 : signed41.CheckedRoutes patches41 entry41 :=
  ⟨signed41_rows,signed41_total,signedCosts41,signedSym41,signed41_pairs,supports41,
    by decide,by decide,allSigned41,signedLinks41⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support41 : ∀ Y, State Y (strong.row 41) → Price.Compatible Y (strong.row 41) →
    Full Y (strong.row 41) → Packed.Bern.Nonedges Y (strong.row 41) →
    Strong.Angles (strong.row 41) Y → ceiling < energy Y :=
  by rw [← signed41_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned41

end T22.Census
