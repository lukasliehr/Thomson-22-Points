import T22.ForcePlainProof475111
import T22.ForcePlainProof475112
import T22.ForcePlainProof475222
import T22.ForcePlainProof475000
import T22.ForcePlainProof475001
import T22.ForcePlainProof475002
import T22.ForcePlainProof475110
import T22.ForcePlainProof475012
import T22.ForcePlainProof475220
import T22.ForcePlainProof475221

namespace T22.ForcePlain
theorem all475 (hw : w475 ∈ Two.witnesses) (i j k : Index) :
    Valid w475 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact (checked475000 hw)
  · exact (checked475001 hw)
  · exact (checked475002 hw)
  · exact (swap23 hw (checked475001 hw))
  · exact (swap12 hw (swap23 hw (checked475110 hw)))
  · exact (checked475012 hw)
  · exact (swap23 hw (checked475002 hw))
  · exact (swap23 hw (checked475012 hw))
  · exact (swap12 hw (swap23 hw (checked475220 hw)))
  · exact (swap12 hw (swap23 hw (checked475001 hw)))
  · exact (swap23 hw (checked475110 hw))
  · exact (swap12 hw (checked475012 hw))
  · exact (checked475110 hw)
  · exact (checked475111 hw)
  · exact (checked475112 hw)
  · exact (swap23 hw (swap12 hw (checked475012 hw)))
  · exact (swap23 hw (checked475112 hw))
  · exact (swap12 hw (swap23 hw (checked475221 hw)))
  · exact (swap12 hw (swap23 hw (checked475002 hw)))
  · exact (swap12 hw (swap23 hw (checked475012 hw)))
  · exact (swap23 hw (checked475220 hw))
  · exact (swap12 hw (swap23 hw (swap12 hw (checked475012 hw))))
  · exact (swap12 hw (swap23 hw (checked475112 hw)))
  · exact (swap23 hw (checked475221 hw))
  · exact (checked475220 hw)
  · exact (checked475221 hw)
  · exact (checked475222 hw)
end T22.ForcePlain
