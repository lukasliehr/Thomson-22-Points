import T22.ForceCntTableEdges
import T22.ForceCntRadial
namespace T22.ForceCnt

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem preparedEdges : rowEdges.Prepared := rowEdges.prepare bitsEdges
  (by norm_num [Data.mass,Data.z,rowEdges,DrawingCounts.m475,DrawingCounts.Row.squareSum,
      scale,Fin.sum_univ_succ,List.getD])
  (by intro e i; cases e <;> fin_cases i <;> constructor <;> decide +kernel)

end T22.ForceCnt
