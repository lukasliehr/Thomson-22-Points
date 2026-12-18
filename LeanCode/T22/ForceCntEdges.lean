import T22.ForceCntProofEdges0
import T22.ForceCntProofEdges1
import T22.ForceCntProofEdges2
import T22.ForceCntProofEdges3
import T22.ForceCntReadyEdges
namespace T22.ForceCnt

theorem completeEdges : rowEdges.Checked :=
  Data.finish checkedEdges0 checkedEdges1 checkedEdges2 checkedEdges3

end T22.ForceCnt
#print axioms T22.ForceCnt.completeEdges
