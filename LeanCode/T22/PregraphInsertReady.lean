import T22.PregraphInsertTable
import T22.PregraphRadial
namespace T22.Pregraph

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem preparedInsert : rowInsert.Prepared := rowInsert.prepare bitsInsert
  (by norm_num [Data.mass,Data.z,rowInsert,DrawingCounts.mesh13,DrawingCounts.Row.squareSum,
      scale,Fin.sum_univ_succ,List.getD])
  (by intro e i; cases e <;> fin_cases i <;> constructor <;> decide +kernel)

end T22.Pregraph

#print axioms T22.Pregraph.preparedInsert
