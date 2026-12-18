import T22.ForceCntTableHt
import T22.ForceCntRadial
namespace T22.ForceCnt

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem preparedHt : rowHt.Prepared := rowHt.prepare bitsHt
  (by norm_num [Data.mass,Data.z,rowHt,DrawingCounts.h475,DrawingCounts.Row.squareSum,
      scale,Fin.sum_univ_succ,List.getD])
  (by intro e i; cases e <;> fin_cases i <;> constructor <;> decide +kernel)

end T22.ForceCnt
