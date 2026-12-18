import T22.ChartFitA01Table
namespace T22.Price.Chart.Fit.Lift.A01
open CAP CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option Elab.async false
theorem part0 : job.sectionOK 0 64 := Job.covers (by decide +kernel)
theorem part64 : job.sectionOK 64 64 := Job.covers (by decide +kernel)
theorem part128 : job.sectionOK 128 64 := Job.covers (by decide +kernel)
theorem part192 : job.sectionOK 192 64 := Job.covers (by decide +kernel)
theorem part256 : job.sectionOK 256 64 := Job.covers (by decide +kernel)
theorem part320 : job.sectionOK 320 64 := Job.covers (by decide +kernel)
theorem part384 : job.sectionOK 384 64 := Job.covers (by decide +kernel)
theorem part448 : job.sectionOK 448 64 := Job.covers (by decide +kernel)
theorem holds : job.sectionOK 0 job.size := (Job.add (a := 0) (n := 64) (k := 448) part0 (Job.add (a := 64) (n := 64) (k := 384) part64 (Job.add (a := 128) (n := 64) (k := 320) part128 (Job.add (a := 192) (n := 64) (k := 256) part192 (Job.add (a := 256) (n := 64) (k := 192) part256 (Job.add (a := 320) (n := 64) (k := 128) part320 (Job.add (a := 384) (n := 64) (k := 64) part384 part448)))))))
#print axioms holds
end T22.Price.Chart.Fit.Lift.A01
