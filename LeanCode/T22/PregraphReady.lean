import T22.PregraphTable
import T22.PregraphRadial
namespace T22.Pregraph

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem preparedPregraph : rowPregraph.Prepared := rowPregraph.prepare bitsPregraph
  (by norm_num [Data.mass,Data.z,rowPregraph,DrawingCounts.mesh12,DrawingCounts.Row.squareSum,
      scale,Fin.sum_univ_succ,List.getD])
  (by intro e i; cases e <;> fin_cases i <;> constructor <;> decide +kernel)

end T22.Pregraph

#print axioms T22.Pregraph.preparedPregraph
