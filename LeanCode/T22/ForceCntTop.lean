import T22.ForceCntProofTop0
import T22.ForceCntProofTop1
import T22.ForceCntProofTop2
import T22.ForceCntProofTop3
import T22.ForceCntReadyTop
namespace T22.ForceCnt

theorem completeTop : rowTop.Checked :=
  Data.finish checkedTop0 checkedTop1 checkedTop2 checkedTop3

end T22.ForceCnt
#print axioms T22.ForceCnt.completeTop
