import T22.RefStrongLinks28

namespace T22.Labelled.Seal
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000
set_option Elab.async false
private theorem cell784 : ordinary28.pass 15 17 12 = true := by decide +kernel
private theorem cell785 : ordinary28.pass 15 20 12 = true := by decide +kernel
private theorem cell786 : ordinary28.pass 21 15 12 = true := by decide +kernel
private theorem cell787 : ordinary28.pass 16 20 12 = true := by decide +kernel
private theorem cell788 : ordinary28.pass 21 16 12 = true := by decide +kernel
private theorem cell789 : ordinary28.pass 18 12 17 = true := by decide +kernel
private theorem cell790 : ordinary28.pass 19 12 17 = true := by decide +kernel
private theorem cell791 : ordinary28.pass 20 12 17 = true := by decide +kernel
private theorem cell792 : ordinary28.pass 18 20 12 = true := by decide +kernel
private theorem cell793 : ordinary28.pass 21 18 12 = true := by decide +kernel
private theorem cell794 : ordinary28.pass 19 20 12 = true := by decide +kernel
private theorem cell795 : ordinary28.pass 19 21 12 = true := by decide +kernel
private theorem cell796 : ordinary28.pass 21 20 12 = true := by decide +kernel
private theorem cell797 : ordinary28.pass 18 13 17 = true := by decide +kernel
private theorem cell798 : ordinary28.pass 13 20 17 = true := by decide +kernel
private theorem cell799 : ordinary28.pass 14 18 17 = true := by decide +kernel
private theorem cell800 : ordinary28.pass 14 20 17 = true := by decide +kernel
private theorem cell801 : ordinary28.pass 15 17 18 = true := by decide +kernel
private theorem cell802 : ordinary28.pass 15 20 17 = true := by decide +kernel
private theorem cell803 : ordinary28.pass 16 18 17 = true := by decide +kernel
private theorem cell804 : ordinary28.pass 16 20 17 = true := by decide +kernel
private theorem cell805 : ordinary28.pass 19 18 17 = true := by decide +kernel
private theorem cell806 : ordinary28.pass 18 20 17 = true := by decide +kernel
private theorem cell807 : ordinary28.pass 21 18 17 = true := by decide +kernel
private theorem cell808 : ordinary28.pass 19 20 17 = true := by decide +kernel
private theorem cell809 : ordinary28.pass 21 20 17 = true := by decide +kernel

theorem strong28_14 : route28.Run ordinary28 784 26 :=
  fun k => by
    fin_cases k
    · exact cell784
    · exact cell785
    · exact cell786
    · exact cell787
    · exact cell788
    · exact cell789
    · exact cell790
    · exact cell791
    · exact cell792
    · exact cell793
    · exact cell794
    · exact cell795
    · exact cell796
    · exact cell797
    · exact cell798
    · exact cell799
    · exact cell800
    · exact cell801
    · exact cell802
    · exact cell803
    · exact cell804
    · exact cell805
    · exact cell806
    · exact cell807
    · exact cell808
    · exact cell809

end T22.Labelled.Seal
