import T22.RefPairProof00
import T22.RefPairProof01
import T22.RefPairProof02
import T22.RefPairProof03
import T22.RefPairProof04
import T22.RefPairProof05
import T22.RefPairProof06
import T22.RefPairProof07
import T22.RefPairProof08
import T22.RefPairProof09
import T22.RefPairProof10
import T22.RefPairProof11
import T22.RefPairProof12
import T22.RefPairProof13
import T22.RefPairProof14
import T22.RefPairProof15
import T22.RefPairProof16
import T22.RefPairProof17
import T22.RefPairProof18
import T22.RefPairProof19
import T22.RefPairProof20

namespace T22.Labelled.Unordered

theorem all_pairs : Pairs :=
  fun i j e => by
    fin_cases i
    · exact pairs00 j e
    · exact pairs01 j e
    · exact pairs02 j e
    · exact pairs03 j e
    · exact pairs04 j e
    · exact pairs05 j e
    · exact pairs06 j e
    · exact pairs07 j e
    · exact pairs08 j e
    · exact pairs09 j e
    · exact pairs10 j e
    · exact pairs11 j e
    · exact pairs12 j e
    · exact pairs13 j e
    · exact pairs14 j e
    · exact pairs15 j e
    · exact pairs16 j e
    · exact pairs17 j e
    · exact pairs18 j e
    · exact pairs19 j e
    · exact pairs20 j e
    · exact (not_lt_of_ge (Fin.le_last _) e).elim

end T22.Labelled.Unordered
