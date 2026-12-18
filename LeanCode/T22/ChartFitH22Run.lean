import T22.ChartFitH22Table
namespace T22.Price.Chart.Fit.Lift.H22
open CAP CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false
theorem part0 : job.sectionOK 0 54 := Job.covers (by decide +kernel)
theorem part54 : job.sectionOK 54 54 := Job.covers (by decide +kernel)
theorem part108 : job.sectionOK 108 54 := Job.covers (by decide +kernel)
theorem part162 : job.sectionOK 162 54 := Job.covers (by decide +kernel)
theorem part216 : job.sectionOK 216 54 := Job.covers (by decide +kernel)
theorem part270 : job.sectionOK 270 54 := Job.covers (by decide +kernel)
theorem part324 : job.sectionOK 324 54 := Job.covers (by decide +kernel)
theorem part378 : job.sectionOK 378 54 := Job.covers (by decide +kernel)
theorem part432 : job.sectionOK 432 54 := Job.covers (by decide +kernel)
theorem part486 : job.sectionOK 486 54 := Job.covers (by decide +kernel)
theorem part540 : job.sectionOK 540 54 := Job.covers (by decide +kernel)
theorem part594 : job.sectionOK 594 54 := Job.covers (by decide +kernel)
theorem part648 : job.sectionOK 648 54 := Job.covers (by decide +kernel)
theorem part702 : job.sectionOK 702 54 := Job.covers (by decide +kernel)
theorem part756 : job.sectionOK 756 54 := Job.covers (by decide +kernel)
theorem part810 : job.sectionOK 810 54 := Job.covers (by decide +kernel)
theorem holds : job.sectionOK 0 job.size := (Job.add (a := 0) (n := 54) (k := 810) part0 (Job.add (a := 54) (n := 54) (k := 756) part54 (Job.add (a := 108) (n := 54) (k := 702) part108 (Job.add (a := 162) (n := 54) (k := 648) part162 (Job.add (a := 216) (n := 54) (k := 594) part216 (Job.add (a := 270) (n := 54) (k := 540) part270 (Job.add (a := 324) (n := 54) (k := 486) part324 (Job.add (a := 378) (n := 54) (k := 432) part378 (Job.add (a := 432) (n := 54) (k := 378) part432 (Job.add (a := 486) (n := 54) (k := 324) part486 (Job.add (a := 540) (n := 54) (k := 270) part540 (Job.add (a := 594) (n := 54) (k := 216) part594 (Job.add (a := 648) (n := 54) (k := 162) part648 (Job.add (a := 702) (n := 54) (k := 108) part702 (Job.add (a := 756) (n := 54) (k := 54) part756 part810)))))))))))))))
#print axioms holds
end T22.Price.Chart.Fit.Lift.H22
