import T22.ForceCntProofHt0
import T22.ForceCntProofHt1
import T22.ForceCntProofHt2
import T22.ForceCntProofHt3
import T22.ForceCntReadyHt
namespace T22.ForceCnt

theorem completeHt : rowHt.Checked :=
  Data.finish checkedHt0 checkedHt1 checkedHt2 checkedHt3

end T22.ForceCnt
#print axioms T22.ForceCnt.completeHt
