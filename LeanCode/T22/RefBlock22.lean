import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step616 : Fast.pass 14 5 13 = true := by decide +kernel
private theorem step617 : Fast.pass 18 13 5 = true := by decide +kernel
private theorem step618 : Fast.pass 13 20 5 = true := by decide +kernel
private theorem step619 : Fast.pass 17 5 14 = true := by decide +kernel
private theorem step620 : Fast.pass 14 18 5 = true := by decide +kernel
private theorem step621 : Fast.pass 14 5 20 = true := by decide +kernel
private theorem step622 : Fast.pass 14 5 21 = true := by decide +kernel
private theorem step623 : Fast.pass 17 15 5 = true := by decide +kernel
private theorem step624 : Fast.pass 21 15 5 = true := by decide +kernel
private theorem step625 : Fast.pass 17 5 16 = true := by decide +kernel
private theorem step626 : Fast.pass 16 21 5 = true := by decide +kernel
private theorem step627 : Fast.pass 17 18 5 = true := by decide +kernel
private theorem step628 : Fast.pass 17 20 5 = true := by decide +kernel
private theorem step629 : Fast.pass 17 21 5 = true := by decide +kernel
private theorem step630 : Fast.pass 18 19 5 = true := by decide +kernel
private theorem step631 : Fast.pass 21 5 18 = true := by decide +kernel
private theorem step632 : Fast.pass 21 5 20 = true := by decide +kernel
private theorem step633 : Fast.pass 6 8 7 = true := by decide +kernel
private theorem step634 : Fast.pass 6 13 7 = true := by decide +kernel
private theorem step635 : Fast.pass 6 14 7 = true := by decide +kernel
private theorem step636 : Fast.pass 7 15 6 = true := by decide +kernel
private theorem step637 : Fast.pass 6 16 7 = true := by decide +kernel
private theorem step638 : Fast.pass 7 17 6 = true := by decide +kernel
private theorem step639 : Fast.pass 6 7 20 = true := by decide +kernel
private theorem step640 : Fast.pass 7 21 6 = true := by decide +kernel
private theorem step641 : Fast.pass 6 9 8 = true := by decide +kernel
private theorem step642 : Fast.pass 6 11 8 = true := by decide +kernel
private theorem step643 : Fast.pass 6 18 8 = true := by decide +kernel

theorem run22 : Run 616 28 :=
  fun k => by
    fin_cases k
    · exact step616
    · exact step617
    · exact step618
    · exact step619
    · exact step620
    · exact step621
    · exact step622
    · exact step623
    · exact step624
    · exact step625
    · exact step626
    · exact step627
    · exact step628
    · exact step629
    · exact step630
    · exact step631
    · exact step632
    · exact step633
    · exact step634
    · exact step635
    · exact step636
    · exact step637
    · exact step638
    · exact step639
    · exact step640
    · exact step641
    · exact step642
    · exact step643

end T22.Labelled.Fold
