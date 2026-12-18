import T22.RefSignedCovered32
import T22.RefSignedPairs32

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports32 : SoundPatches patches32 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 7014294125007) (consSound (common_support Strong.Model.accurate true 101592622817396304) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 19357481499084) (consSound (common_support Strong.Model.accurate true 167550756612150497) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 6510631138645) (consSound (common_support Strong.Model.accurate true 503831866893973236) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 690432206726034185) (consSound (common_support Strong.Model.accurate true 7093421187440) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 9339861022718) (consSound (common_support Strong.Model.accurate true 381248531585053581) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 28243301604826) (consSound (common_support Strong.Model.accurate true 60640355769564) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 14804467924088) (consSound (common_support Strong.Model.accurate true 696574709770742533) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 19760718869535) (consSound (common_support Strong.Model.accurate true 406185344450759337) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 8973306649766) (consSound (common_support Strong.Model.accurate true 421722591578515864) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 6510631138645) (consSound (common_support Strong.Model.accurate true 503831866893973236) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 8973306649766) (consSound (common_support Strong.Model.accurate true 421722591578515864) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 19760718869535) (consSound (common_support Strong.Model.accurate true 406185344450759337) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 15499642841185) (consSound (common_support Strong.Model.accurate true 821138037120172023) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 23718115045423) (consSound (common_support Strong.Model.accurate true 100637819937588) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 15499642841185) (consSound (common_support Strong.Model.accurate true 821138037120172023) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 9339861022718) (consSound (common_support Strong.Model.accurate true 381248531585053581) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 690432206726034185) (consSound (common_support Strong.Model.accurate true 7093421187440) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 7014294125007) (consSound (common_support Strong.Model.accurate true 101592622817396304) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 19357481499084) (consSound (common_support Strong.Model.accurate true 167550756612150497) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 14804467924088) (consSound (common_support Strong.Model.accurate true 696574709770742533) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 23718115045423) (consSound (common_support Strong.Model.accurate true 100637819937588) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 28243301604826) (consSound (common_support Strong.Model.accurate true 60640355769564) nilSound))

theorem verifiedSigned32 : signed32.CheckedRoutes patches32 entry32 :=
  ⟨signed32_rows,signed32_total,signedCosts32,signedSym32,signed32_pairs,supports32,
    by decide,by decide,allSigned32,signedLinks32⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support32 : ∀ Y, State Y (strong.row 32) → Price.Compatible Y (strong.row 32) →
    Full Y (strong.row 32) → Packed.Bern.Nonedges Y (strong.row 32) →
    Strong.Angles (strong.row 32) Y → ceiling < energy Y :=
  by rw [← signed32_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned32

end T22.Census
