import T22.RefSignedCovered53
import T22.RefSignedPairs53
import T22.LocalPatch

namespace T22.Labelled.Seal
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

private theorem consSound {t : Patch} {l : List Patch} (ht : t.sound) (h : ∀ v ∈ l, v.sound) :
    ∀ v ∈ t :: l, v.sound :=
  fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ ht) (h v)
private theorem nilSound : ∀ v ∈ ([] : List Patch), v.sound :=
  fun _ h => (List.not_mem_nil h).elim

theorem supports53 : SoundPatches patches53 :=
  fun k => by
    fin_cases k
    · exact (consSound (spece4434184531c_sound 30705872347202) (consSound (spec7d91a10ba78d_sound 2583649752198045463) nilSound))
    · exact (consSound (spece4434184531c_sound 13483331970732) (consSound (spec79961f751587_sound 151657982113513711) nilSound))
    · exact (consSound (spece4434184531c_sound 41236404463353) (consSound (spec28769e861ad8_sound 1382144434794194169) nilSound))
    · exact (consSound (spece4434184531c_sound 36461064171585) (consSound (spec7eb3e95d2f00_sound 2110219406431571090) nilSound))
    · exact (consSound (spece4434184531c_sound 30705872347202) (consSound (spec7d91a10ba78d_sound 2583649752198045463) nilSound))
    · exact (consSound (spece4434184531c_sound 36461064171585) (consSound (spec7eb3e95d2f00_sound 2110219406431571090) nilSound))
    · exact (consSound (spece4434184531c_sound 27540686086822) (consSound (spec4c7ebffa15ab_sound 2302149089675628742) nilSound))
    · exact (consSound (spece4434184531c_sound 13483331970732) (consSound (spec79961f751587_sound 151657982113513711) nilSound))
    · exact (consSound (spece4434184531c_sound 27540686086822) (consSound (spec4c7ebffa15ab_sound 2302149089675628742) nilSound))
    · exact (consSound (spece4434184531c_sound 80123601041954) (consSound (spec8f6a7ee2681c_sound 2824819444713431259) nilSound))
    · exact (consSound (spece4434184531c_sound 27540686086822) (consSound (spec4c7ebffa15ab_sound 2302149089675628742) nilSound))
    · exact (consSound (spece4434184531c_sound 13483331970732) (consSound (spec79961f751587_sound 151657982113513711) nilSound))
    · exact (consSound (spece4434184531c_sound 41236404463353) (consSound (spec28769e861ad8_sound 1382144434794194169) nilSound))
    · exact (consSound (spece4434184531c_sound 80123601041954) (consSound (spec8f6a7ee2681c_sound 2824819444713431259) nilSound))
    · exact (consSound (spece4434184531c_sound 41236404463353) (consSound (spec28769e861ad8_sound 1382144434794194169) nilSound))
    · exact (consSound (spece4434184531c_sound 30705872347202) (consSound (spec7d91a10ba78d_sound 2583649752198045463) nilSound))
    · exact (consSound (spece4434184531c_sound 36461064171585) (consSound (spec7eb3e95d2f00_sound 2110219406431571090) nilSound))
    · exact (consSound (spece4434184531c_sound 41236404463353) (consSound (spec28769e861ad8_sound 1382144434794194169) nilSound))
    · exact (consSound (spece4434184531c_sound 13483331970732) (consSound (spec79961f751587_sound 151657982113513711) nilSound))
    · exact (consSound (spece4434184531c_sound 27540686086822) (consSound (spec4c7ebffa15ab_sound 2302149089675628742) nilSound))
    · exact (consSound (spece4434184531c_sound 36461064171585) (consSound (spec7eb3e95d2f00_sound 2110219406431571090) nilSound))
    · exact (consSound (spece4434184531c_sound 30705872347202) (consSound (spec7d91a10ba78d_sound 2583649752198045463) nilSound))

theorem verifiedSigned53 : signed53.CheckedRoutes patches53 entry53 :=
  ⟨signed53_rows,signed53_total,signedCosts53,signedSym53,signed53_pairs,supports53,
    by decide,by decide,allSigned53,signedLinks53⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem support53 : ∀ Y, State Y (strong.row 53) → Price.Compatible Y (strong.row 53) →
    Full Y (strong.row 53) → Packed.Bern.Nonedges Y (strong.row 53) →
    Strong.Angles (strong.row 53) Y → ceiling < energy Y :=
  by rw [← signed53_graph]
     exact fun _ => Case.exclude_routes _ _ verifiedSigned53

end T22.Census
