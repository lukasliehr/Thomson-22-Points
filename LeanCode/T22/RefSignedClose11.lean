import T22.RefSignedCovered11
import T22.RefSignedPairs11
import T22.LocalPatch

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports11 : SoundPatches patches11 :=
  fun k => by
    fin_cases k
    · exact (consSound (common_support Strong.Model.accurate false 63566877367646) (consSound (spec986fc9684498_sound 1853971238264165909) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 63566877367646) (consSound (spec986fc9684498_sound 1853971238264165909) nilSound))
    · exact (consSound (spec49426adc2f43_sound 27669561342450665) (consSound (common_support Strong.Model.accurate true 183846451525065) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 86165140613414) (consSound (specb841708df604_sound 1906869054556168084) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 104109483035581) (consSound (specc3d3de2e16cf_sound 1106147496533966176) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 109577089838302) (consSound (spec451b75b40384_sound 2012272727254063505) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 289319615771061) (consSound (specf469d968bef9_sound 1637325324228349840) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 109577089838302) (consSound (spec451b75b40384_sound 2012272727254063505) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 104109483035581) (consSound (specc3d3de2e16cf_sound 1106147496533966176) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 86165140613414) (consSound (specb841708df604_sound 1906869054556168084) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 338035955606786) (consSound (spec52fdf95b05af_sound 1777274462713221490) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 131076440888270) (consSound (spec4dba1978540c_sound 1842428637052788926) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 84882395144332) (consSound (common_support Strong.Model.accurate true 220605826581639605) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 100612433053544) (consSound (spec8d026ebddda9_sound 1408097040231226702) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 342307692982875) (consSound (spec211d702c8de9_sound 1374785689145618973) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 100612433053544) (consSound (spec8d026ebddda9_sound 1408097040231226702) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 84882395144332) (consSound (common_support Strong.Model.accurate true 220605826581639605) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 131076440888270) (consSound (spec4dba1978540c_sound 1842428637052788926) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 192730227312217) (consSound (spec10677932aa38_sound 1453818979889843824) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 83042671564000) (consSound (common_support Strong.Model.accurate true 2800945975101963) nilSound))
    · exact (consSound (specedcedb704244_sound 470408790935991) (consSound (common_support Strong.Model.accurate true 238966075396922) nilSound))
    · exact (consSound (common_support Strong.Model.accurate false 83042671564000) (consSound (common_support Strong.Model.accurate true 2800945975101963) nilSound))

theorem verifiedSigned11 : signed11.CheckedRoutes patches11 entry11 :=
  ⟨signed11_rows,signed11_total,signedCosts11,signedSym11,signed11_pairs,supports11,
    by decide,by decide,allSigned11,signedLinks11⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support11 : ∀ Y, State Y (strong.row 11) → Price.Compatible Y (strong.row 11) →
    Full Y (strong.row 11) → Packed.Bern.Nonedges Y (strong.row 11) →
    Strong.Angles (strong.row 11) Y → ceiling < energy Y :=
  by rw [← signed11_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned11

end T22.Census
