import T22.ForcePlainProof515111
import T22.ForcePlainProof515112
import T22.ForcePlainProof515222
import T22.ForcePlainProof515000
import T22.ForcePlainProof515001
import T22.ForcePlainProof515002
import T22.ForcePlainProof515110
import T22.ForcePlainProof515012
import T22.ForcePlainProof515220
import T22.ForcePlainProof515221

namespace T22.ForcePlain
theorem all515 (hw : w515 ∈ Two.witnesses) (i j k : Index) :
    Valid w515 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact (checked515000 hw)
  · exact (checked515001 hw)
  · exact (checked515002 hw)
  · exact (swap23 hw (checked515001 hw))
  · exact (swap12 hw (swap23 hw (checked515110 hw)))
  · exact (checked515012 hw)
  · exact (swap23 hw (checked515002 hw))
  · exact (swap23 hw (checked515012 hw))
  · exact (swap12 hw (swap23 hw (checked515220 hw)))
  · exact (swap12 hw (swap23 hw (checked515001 hw)))
  · exact (swap23 hw (checked515110 hw))
  · exact (swap12 hw (checked515012 hw))
  · exact (checked515110 hw)
  · exact (checked515111 hw)
  · exact (checked515112 hw)
  · exact (swap23 hw (swap12 hw (checked515012 hw)))
  · exact (swap23 hw (checked515112 hw))
  · exact (swap12 hw (swap23 hw (checked515221 hw)))
  · exact (swap12 hw (swap23 hw (checked515002 hw)))
  · exact (swap12 hw (swap23 hw (checked515012 hw)))
  · exact (swap23 hw (checked515220 hw))
  · exact (swap12 hw (swap23 hw (swap12 hw (checked515012 hw))))
  · exact (swap12 hw (swap23 hw (checked515112 hw)))
  · exact (swap23 hw (checked515221 hw))
  · exact (checked515220 hw)
  · exact (checked515221 hw)
  · exact (checked515222 hw)
end T22.ForcePlain
