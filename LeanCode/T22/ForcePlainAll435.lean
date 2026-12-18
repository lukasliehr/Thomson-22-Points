import T22.ForcePlainProof435111
import T22.ForcePlainProof435112
import T22.ForcePlainProof435222
import T22.ForcePlainProof435000
import T22.ForcePlainProof435001
import T22.ForcePlainProof435002
import T22.ForcePlainProof435110
import T22.ForcePlainProof435012
import T22.ForcePlainProof435220
import T22.ForcePlainProof435221

namespace T22.ForcePlain
theorem all435 (hw : w435 ∈ Two.witnesses) (i j k : Index) :
    Valid w435 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact (checked435000 hw)
  · exact (checked435001 hw)
  · exact (checked435002 hw)
  · exact (swap23 hw (checked435001 hw))
  · exact (swap12 hw (swap23 hw (checked435110 hw)))
  · exact (checked435012 hw)
  · exact (swap23 hw (checked435002 hw))
  · exact (swap23 hw (checked435012 hw))
  · exact (swap12 hw (swap23 hw (checked435220 hw)))
  · exact (swap12 hw (swap23 hw (checked435001 hw)))
  · exact (swap23 hw (checked435110 hw))
  · exact (swap12 hw (checked435012 hw))
  · exact (checked435110 hw)
  · exact (checked435111 hw)
  · exact (checked435112 hw)
  · exact (swap23 hw (swap12 hw (checked435012 hw)))
  · exact (swap23 hw (checked435112 hw))
  · exact (swap12 hw (swap23 hw (checked435221 hw)))
  · exact (swap12 hw (swap23 hw (checked435002 hw)))
  · exact (swap12 hw (swap23 hw (checked435012 hw)))
  · exact (swap23 hw (checked435220 hw))
  · exact (swap12 hw (swap23 hw (swap12 hw (checked435012 hw))))
  · exact (swap12 hw (swap23 hw (checked435112 hw)))
  · exact (swap23 hw (checked435221 hw))
  · exact (checked435220 hw)
  · exact (checked435221 hw)
  · exact (checked435222 hw)
end T22.ForcePlain
