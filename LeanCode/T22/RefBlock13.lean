import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step364 : Fast.pass 10 5 2 = true := by decide +kernel
private theorem step365 : Fast.pass 11 2 5 = true := by decide +kernel
private theorem step366 : Fast.pass 12 5 2 = true := by decide +kernel
private theorem step367 : Fast.pass 2 13 5 = true := by decide +kernel
private theorem step368 : Fast.pass 14 5 2 = true := by decide +kernel
private theorem step369 : Fast.pass 16 2 5 = true := by decide +kernel
private theorem step370 : Fast.pass 17 5 2 = true := by decide +kernel
private theorem step371 : Fast.pass 2 18 5 = true := by decide +kernel
private theorem step372 : Fast.pass 2 20 5 = true := by decide +kernel
private theorem step373 : Fast.pass 21 2 5 = true := by decide +kernel
private theorem step374 : Fast.pass 6 2 7 = true := by decide +kernel
private theorem step375 : Fast.pass 6 2 9 = true := by decide +kernel
private theorem step376 : Fast.pass 6 2 11 = true := by decide +kernel
private theorem step377 : Fast.pass 6 2 18 = true := by decide +kernel
private theorem step378 : Fast.pass 6 2 20 = true := by decide +kernel
private theorem step379 : Fast.pass 7 9 2 = true := by decide +kernel
private theorem step380 : Fast.pass 7 10 2 = true := by decide +kernel
private theorem step381 : Fast.pass 11 2 7 = true := by decide +kernel
private theorem step382 : Fast.pass 7 12 2 = true := by decide +kernel
private theorem step383 : Fast.pass 7 13 2 = true := by decide +kernel
private theorem step384 : Fast.pass 7 15 2 = true := by decide +kernel
private theorem step385 : Fast.pass 7 16 2 = true := by decide +kernel
private theorem step386 : Fast.pass 7 18 2 = true := by decide +kernel
private theorem step387 : Fast.pass 7 20 2 = true := by decide +kernel
private theorem step388 : Fast.pass 7 21 2 = true := by decide +kernel
private theorem step389 : Fast.pass 2 9 8 = true := by decide +kernel
private theorem step390 : Fast.pass 11 2 8 = true := by decide +kernel
private theorem step391 : Fast.pass 2 8 18 = true := by decide +kernel

theorem run13 : Run 364 28 :=
  fun k => by
    fin_cases k
    · exact step364
    · exact step365
    · exact step366
    · exact step367
    · exact step368
    · exact step369
    · exact step370
    · exact step371
    · exact step372
    · exact step373
    · exact step374
    · exact step375
    · exact step376
    · exact step377
    · exact step378
    · exact step379
    · exact step380
    · exact step381
    · exact step382
    · exact step383
    · exact step384
    · exact step385
    · exact step386
    · exact step387
    · exact step388
    · exact step389
    · exact step390
    · exact step391

end T22.Labelled.Fold
