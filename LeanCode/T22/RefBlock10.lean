import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step280 : Fast.pass 7 1 16 = true := by decide +kernel
private theorem step281 : Fast.pass 7 1 17 = true := by decide +kernel
private theorem step282 : Fast.pass 7 1 18 = true := by decide +kernel
private theorem step283 : Fast.pass 7 1 20 = true := by decide +kernel
private theorem step284 : Fast.pass 7 1 21 = true := by decide +kernel
private theorem step285 : Fast.pass 9 1 8 = true := by decide +kernel
private theorem step286 : Fast.pass 10 8 1 = true := by decide +kernel
private theorem step287 : Fast.pass 11 8 1 = true := by decide +kernel
private theorem step288 : Fast.pass 12 1 8 = true := by decide +kernel
private theorem step289 : Fast.pass 1 8 13 = true := by decide +kernel
private theorem step290 : Fast.pass 1 8 14 = true := by decide +kernel
private theorem step291 : Fast.pass 1 8 15 = true := by decide +kernel
private theorem step292 : Fast.pass 1 8 16 = true := by decide +kernel
private theorem step293 : Fast.pass 17 1 8 = true := by decide +kernel
private theorem step294 : Fast.pass 1 18 8 = true := by decide +kernel
private theorem step295 : Fast.pass 1 8 20 = true := by decide +kernel
private theorem step296 : Fast.pass 1 8 21 = true := by decide +kernel
private theorem step297 : Fast.pass 9 1 10 = true := by decide +kernel
private theorem step298 : Fast.pass 12 9 1 = true := by decide +kernel
private theorem step299 : Fast.pass 9 1 13 = true := by decide +kernel
private theorem step300 : Fast.pass 9 1 14 = true := by decide +kernel
private theorem step301 : Fast.pass 9 1 15 = true := by decide +kernel
private theorem step302 : Fast.pass 9 16 1 = true := by decide +kernel
private theorem step303 : Fast.pass 17 9 1 = true := by decide +kernel
private theorem step304 : Fast.pass 9 1 20 = true := by decide +kernel
private theorem step305 : Fast.pass 9 1 21 = true := by decide +kernel
private theorem step306 : Fast.pass 12 1 10 = true := by decide +kernel
private theorem step307 : Fast.pass 1 13 10 = true := by decide +kernel

theorem run10 : Run 280 28 :=
  fun k => by
    fin_cases k
    · exact step280
    · exact step281
    · exact step282
    · exact step283
    · exact step284
    · exact step285
    · exact step286
    · exact step287
    · exact step288
    · exact step289
    · exact step290
    · exact step291
    · exact step292
    · exact step293
    · exact step294
    · exact step295
    · exact step296
    · exact step297
    · exact step298
    · exact step299
    · exact step300
    · exact step301
    · exact step302
    · exact step303
    · exact step304
    · exact step305
    · exact step306
    · exact step307

end T22.Labelled.Fold
