import T22.RefSignedLinks53

namespace T22.Labelled.Seal
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option Elab.async false
private theorem cell448 : signed53.pass 7 19 9 = true := by decide +kernel
private theorem cell449 : signed53.pass 7 20 9 = true := by decide +kernel
private theorem cell450 : signed53.pass 21 9 7 = true := by decide +kernel
private theorem cell451 : signed53.pass 7 14 13 = true := by decide +kernel
private theorem cell452 : signed53.pass 15 7 13 = true := by decide +kernel
private theorem cell453 : signed53.pass 7 16 13 = true := by decide +kernel
private theorem cell454 : signed53.pass 7 13 17 = true := by decide +kernel
private theorem cell455 : signed53.pass 7 13 19 = true := by decide +kernel
private theorem cell456 : signed53.pass 7 20 13 = true := by decide +kernel
private theorem cell457 : signed53.pass 21 7 13 = true := by decide +kernel
private theorem cell458 : signed53.pass 8 13 9 = true := by decide +kernel
private theorem cell459 : signed53.pass 14 8 9 = true := by decide +kernel
private theorem cell460 : signed53.pass 15 8 9 = true := by decide +kernel
private theorem cell461 : signed53.pass 17 9 8 = true := by decide +kernel
private theorem cell462 : signed53.pass 19 9 8 = true := by decide +kernel
private theorem cell463 : signed53.pass 20 8 9 = true := by decide +kernel
private theorem cell464 : signed53.pass 21 9 8 = true := by decide +kernel
private theorem cell465 : signed53.pass 14 8 13 = true := by decide +kernel
private theorem cell466 : signed53.pass 15 8 13 = true := by decide +kernel
private theorem cell467 : signed53.pass 16 8 13 = true := by decide +kernel
private theorem cell468 : signed53.pass 17 8 13 = true := by decide +kernel
private theorem cell469 : signed53.pass 20 8 13 = true := by decide +kernel
private theorem cell470 : signed53.pass 21 8 13 = true := by decide +kernel
private theorem cell471 : signed53.pass 14 13 9 = true := by decide +kernel
private theorem cell472 : signed53.pass 15 13 9 = true := by decide +kernel
private theorem cell473 : signed53.pass 16 9 13 = true := by decide +kernel
private theorem cell474 : signed53.pass 21 9 13 = true := by decide +kernel
private theorem cell475 : signed53.pass 15 14 9 = true := by decide +kernel
private theorem cell476 : signed53.pass 14 16 9 = true := by decide +kernel
private theorem cell477 : signed53.pass 17 9 14 = true := by decide +kernel
private theorem cell478 : signed53.pass 14 20 9 = true := by decide +kernel
private theorem cell479 : signed53.pass 21 9 14 = true := by decide +kernel
private theorem cell480 : signed53.pass 15 16 9 = true := by decide +kernel
private theorem cell481 : signed53.pass 15 17 9 = true := by decide +kernel
private theorem cell482 : signed53.pass 15 20 9 = true := by decide +kernel
private theorem cell483 : signed53.pass 21 15 9 = true := by decide +kernel
private theorem cell484 : signed53.pass 16 20 9 = true := by decide +kernel
private theorem cell485 : signed53.pass 21 16 9 = true := by decide +kernel
private theorem cell486 : signed53.pass 17 20 9 = true := by decide +kernel
private theorem cell487 : signed53.pass 21 17 9 = true := by decide +kernel
private theorem cell488 : signed53.pass 21 20 9 = true := by decide +kernel

theorem signed53_4 : entry53.Run signed53 448 41 :=
  fun k => by
    fin_cases k
    · exact cell448
    · exact cell449
    · exact cell450
    · exact cell451
    · exact cell452
    · exact cell453
    · exact cell454
    · exact cell455
    · exact cell456
    · exact cell457
    · exact cell458
    · exact cell459
    · exact cell460
    · exact cell461
    · exact cell462
    · exact cell463
    · exact cell464
    · exact cell465
    · exact cell466
    · exact cell467
    · exact cell468
    · exact cell469
    · exact cell470
    · exact cell471
    · exact cell472
    · exact cell473
    · exact cell474
    · exact cell475
    · exact cell476
    · exact cell477
    · exact cell478
    · exact cell479
    · exact cell480
    · exact cell481
    · exact cell482
    · exact cell483
    · exact cell484
    · exact cell485
    · exact cell486
    · exact cell487
    · exact cell488

end T22.Labelled.Seal
