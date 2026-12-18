import T22.ForceCntProofWide0
import T22.ForceCntProofWide1
import T22.ForceCntProofWide2
import T22.ForceCntProofWide3
import T22.ForceCntReadyWide
namespace T22.ForceCnt

theorem completeWide : rowWide.Checked :=
  Data.finish checkedWide0 checkedWide1 checkedWide2 checkedWide3

end T22.ForceCnt
#print axioms T22.ForceCnt.completeWide
