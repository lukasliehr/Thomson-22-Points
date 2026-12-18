import T22.LocalStrongReduced
import T22.RefSignedClose0
import T22.RefSignedClose3
import T22.RefSignedClose10
import T22.RefSignedClose11
import T22.RefSignedClose14
import T22.RefSignedClose26
import T22.RefSignedClose32
import T22.RefSignedClose33
import T22.RefSignedClose41
import T22.RefSignedClose45
import T22.RefSignedClose53
import T22.RefSignedClose54


/-! All twelve signed-angle comparisons on the ordered 62-row graph list.
The hypotheses are the actual all-contact domain and angle identities. -/
namespace T22.Strong
open Census

theorem signed : Signed :=
  fun i hi => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact support0
    · exact support3
    · exact support10
    · exact support11
    · exact support14
    · exact support26
    · exact support32
    · exact support33
    · exact support41
    · exact support45
    · exact support53
    · exact support54

end T22.Strong
