import WangEight.OddMidPacked
import WangEight.OddCapProof0
import WangEight.OddMidNumeric0_0
import WangEight.OddMidNumeric0_1
import WangEight.OddMidNumeric0_2
import WangEight.OddMidNumeric0_3
import WangEight.OddMidNumeric0_4
import WangEight.OddMidNumeric0_5
import WangEight.OddSharedCaps0_1

namespace WangEight.Odd.Middle
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem orientation_0_0_0 : checkOrientation 0 (binaryDigits 0) 0 := by
  apply orientation_of_valid 0 0 0 candidate_0_0_0 numeric_0_0_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_0_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_0_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_0_0.symm

theorem orientation_0_0_1 : checkOrientation 0 (binaryDigits 0) 1 := by
  apply orientation_of_valid 0 0 1 candidate_0_0_1 numeric_0_0_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_0_1.start≤3) h)
  · intro _; exact Packed.cap_0_4_0_1.symm
  · intro _; exact Packed.cap_0_5_0_1.symm

theorem orientation_0_1_0 : checkOrientation 0 (binaryDigits 1) 0 := by
  apply orientation_of_valid 0 1 0 candidate_0_1_0 numeric_0_1_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_1_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_1_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_1_0.symm

theorem orientation_0_1_1 : checkOrientation 0 (binaryDigits 1) 1 := by
  apply orientation_of_valid 0 1 1 candidate_0_1_1 numeric_0_1_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_1_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_1_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_1_1.symm

theorem orientation_0_2_0 : checkOrientation 0 (binaryDigits 2) 0 := by
  apply orientation_of_valid 0 2 0 candidate_0_2_0 numeric_0_2_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_2_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_2_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_2_0.symm

theorem orientation_0_2_1 : checkOrientation 0 (binaryDigits 2) 1 := by
  apply orientation_of_valid 0 2 1 candidate_0_2_1 numeric_0_2_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_2_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_2_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_2_1.symm

theorem orientation_0_3_0 : checkOrientation 0 (binaryDigits 3) 0 := by
  apply orientation_of_valid 0 3 0 candidate_0_3_0 numeric_0_3_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_3_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_3_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_3_0.symm

theorem orientation_0_3_1 : checkOrientation 0 (binaryDigits 3) 1 := by
  apply orientation_of_valid 0 3 1 candidate_0_3_1 numeric_0_3_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_3_1.start≤3) h)
  · intro _; exact Packed.cap_0_4_3_1.symm
  · intro _; exact Packed.cap_0_5_3_1.symm

theorem orientation_0_4_0 : checkOrientation 0 (binaryDigits 4) 0 := by
  apply orientation_of_valid 0 4 0 candidate_0_4_0 numeric_0_4_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_4_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_4_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_4_0.symm

theorem orientation_0_4_1 : checkOrientation 0 (binaryDigits 4) 1 := by
  apply orientation_of_valid 0 4 1 candidate_0_4_1 numeric_0_4_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_4_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_4_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_4_1.symm

theorem orientation_0_5_0 : checkOrientation 0 (binaryDigits 5) 0 := by
  apply orientation_of_valid 0 5 0 candidate_0_5_0 numeric_0_5_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_5_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_5_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_5_0.symm

theorem orientation_0_5_1 : checkOrientation 0 (binaryDigits 5) 1 := by
  apply orientation_of_valid 0 5 1 candidate_0_5_1 numeric_0_5_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_5_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_5_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_5_1.start≤5) h)

theorem orientation_0_6_0 : checkOrientation 0 (binaryDigits 6) 0 := by
  apply orientation_of_valid 0 6 0 candidate_0_6_0 numeric_0_6_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_6_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_6_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_6_0.symm

theorem orientation_0_6_1 : checkOrientation 0 (binaryDigits 6) 1 := by
  apply orientation_of_valid 0 6 1 candidate_0_6_1 numeric_0_6_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_6_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_6_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_6_1.symm

theorem orientation_0_7_0 : checkOrientation 0 (binaryDigits 7) 0 := by
  apply orientation_of_valid 0 7 0 candidate_0_7_0 numeric_0_7_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_7_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_7_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_7_0.symm

theorem orientation_0_7_1 : checkOrientation 0 (binaryDigits 7) 1 := by
  apply orientation_of_valid 0 7 1 candidate_0_7_1 numeric_0_7_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_7_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_7_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_7_1.symm

theorem orientation_0_8_0 : checkOrientation 0 (binaryDigits 8) 0 := by
  apply orientation_of_valid 0 8 0 candidate_0_8_0 numeric_0_8_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_8_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_8_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_8_0.symm

theorem orientation_0_8_1 : checkOrientation 0 (binaryDigits 8) 1 := by
  apply orientation_of_valid 0 8 1 candidate_0_8_1 numeric_0_8_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_8_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_8_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_8_1.symm

theorem orientation_0_9_0 : checkOrientation 0 (binaryDigits 9) 0 := by
  apply orientation_of_valid 0 9 0 candidate_0_9_0 numeric_0_9_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_9_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_9_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_9_0.symm

theorem orientation_0_9_1 : checkOrientation 0 (binaryDigits 9) 1 := by
  apply orientation_of_valid 0 9 1 candidate_0_9_1 numeric_0_9_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_9_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_9_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_9_1.symm

theorem orientation_0_10_0 : checkOrientation 0 (binaryDigits 10) 0 := by
  apply orientation_of_valid 0 10 0 candidate_0_10_0 numeric_0_10_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_10_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_10_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_10_0.start≤5) h)

theorem orientation_0_10_1 : checkOrientation 0 (binaryDigits 10) 1 := by
  apply orientation_of_valid 0 10 1 candidate_0_10_1 numeric_0_10_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_10_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_10_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_10_1.symm

theorem orientation_0_11_0 : checkOrientation 0 (binaryDigits 11) 0 := by
  apply orientation_of_valid 0 11 0 candidate_0_11_0 numeric_0_11_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_11_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_11_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_11_0.symm

theorem orientation_0_11_1 : checkOrientation 0 (binaryDigits 11) 1 := by
  apply orientation_of_valid 0 11 1 candidate_0_11_1 numeric_0_11_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_11_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_11_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_11_1.symm

theorem orientation_0_12_0 : checkOrientation 0 (binaryDigits 12) 0 := by
  apply orientation_of_valid 0 12 0 candidate_0_12_0 numeric_0_12_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_12_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_12_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_12_0.symm

theorem orientation_0_12_1 : checkOrientation 0 (binaryDigits 12) 1 := by
  apply orientation_of_valid 0 12 1 candidate_0_12_1 numeric_0_12_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_12_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_12_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_12_1.symm

theorem orientation_0_13_0 : checkOrientation 0 (binaryDigits 13) 0 := by
  apply orientation_of_valid 0 13 0 candidate_0_13_0 numeric_0_13_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_13_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_13_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_13_0.symm

theorem orientation_0_13_1 : checkOrientation 0 (binaryDigits 13) 1 := by
  apply orientation_of_valid 0 13 1 candidate_0_13_1 numeric_0_13_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_13_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_13_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_13_1.symm

theorem orientation_0_14_0 : checkOrientation 0 (binaryDigits 14) 0 := by
  apply orientation_of_valid 0 14 0 candidate_0_14_0 numeric_0_14_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_14_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_14_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_14_0.symm

theorem orientation_0_14_1 : checkOrientation 0 (binaryDigits 14) 1 := by
  apply orientation_of_valid 0 14 1 candidate_0_14_1 numeric_0_14_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_14_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_14_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_14_1.symm

theorem orientation_0_15_0 : checkOrientation 0 (binaryDigits 15) 0 := by
  apply orientation_of_valid 0 15 0 candidate_0_15_0 numeric_0_15_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_15_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_15_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_15_0.symm

theorem orientation_0_15_1 : checkOrientation 0 (binaryDigits 15) 1 := by
  apply orientation_of_valid 0 15 1 candidate_0_15_1 numeric_0_15_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_15_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_15_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_15_1.symm
theorem orientation_0_16_0 : checkOrientation 0 (binaryDigits 16) 0 := by
  apply orientation_of_valid 0 16 0 candidate_0_16_0 numeric_0_16_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_16_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_16_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_16_0.symm

theorem orientation_0_16_1 : checkOrientation 0 (binaryDigits 16) 1 := by
  apply orientation_of_valid 0 16 1 candidate_0_16_1 numeric_0_16_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_16_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_16_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_16_1.symm

theorem orientation_0_17_0 : checkOrientation 0 (binaryDigits 17) 0 := by
  apply orientation_of_valid 0 17 0 candidate_0_17_0 numeric_0_17_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_17_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_17_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_17_0.symm

theorem orientation_0_17_1 : checkOrientation 0 (binaryDigits 17) 1 := by
  apply orientation_of_valid 0 17 1 candidate_0_17_1 numeric_0_17_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_17_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_17_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_17_1.symm

theorem orientation_0_18_0 : checkOrientation 0 (binaryDigits 18) 0 := by
  apply orientation_of_valid 0 18 0 candidate_0_18_0 numeric_0_18_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_18_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_18_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_18_0.symm

theorem orientation_0_18_1 : checkOrientation 0 (binaryDigits 18) 1 := by
  apply orientation_of_valid 0 18 1 candidate_0_18_1 numeric_0_18_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_18_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_18_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_18_1.symm

theorem orientation_0_19_0 : checkOrientation 0 (binaryDigits 19) 0 := by
  apply orientation_of_valid 0 19 0 candidate_0_19_0 numeric_0_19_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_19_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_19_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_19_0.symm

theorem orientation_0_19_1 : checkOrientation 0 (binaryDigits 19) 1 := by
  apply orientation_of_valid 0 19 1 candidate_0_19_1 numeric_0_19_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_19_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_19_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_19_1.symm

theorem orientation_0_20_0 : checkOrientation 0 (binaryDigits 20) 0 := by
  apply orientation_of_valid 0 20 0 candidate_0_20_0 numeric_0_20_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_20_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_20_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_20_0.start≤5) h)

theorem orientation_0_20_1 : checkOrientation 0 (binaryDigits 20) 1 := by
  apply orientation_of_valid 0 20 1 candidate_0_20_1 numeric_0_20_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_20_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_20_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_20_1.symm

theorem orientation_0_21_0 : checkOrientation 0 (binaryDigits 21) 0 := by
  apply orientation_of_valid 0 21 0 candidate_0_21_0 numeric_0_21_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_21_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_21_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_21_0.start≤5) h)

theorem orientation_0_21_1 : checkOrientation 0 (binaryDigits 21) 1 := by
  apply orientation_of_valid 0 21 1 candidate_0_21_1 numeric_0_21_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_21_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_21_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_21_1.start≤5) h)

theorem orientation_0_22_0 : checkOrientation 0 (binaryDigits 22) 0 := by
  apply orientation_of_valid 0 22 0 candidate_0_22_0 numeric_0_22_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_22_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_22_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_22_0.symm

theorem orientation_0_22_1 : checkOrientation 0 (binaryDigits 22) 1 := by
  apply orientation_of_valid 0 22 1 candidate_0_22_1 numeric_0_22_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_22_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_22_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_22_1.symm

theorem orientation_0_23_0 : checkOrientation 0 (binaryDigits 23) 0 := by
  apply orientation_of_valid 0 23 0 candidate_0_23_0 numeric_0_23_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_23_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_23_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_23_0.symm

theorem orientation_0_23_1 : checkOrientation 0 (binaryDigits 23) 1 := by
  apply orientation_of_valid 0 23 1 candidate_0_23_1 numeric_0_23_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_23_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_23_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_23_1.symm

theorem orientation_0_24_0 : checkOrientation 0 (binaryDigits 24) 0 := by
  apply orientation_of_valid 0 24 0 candidate_0_24_0 numeric_0_24_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_24_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_24_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_24_0.symm

theorem orientation_0_24_1 : checkOrientation 0 (binaryDigits 24) 1 := by
  apply orientation_of_valid 0 24 1 candidate_0_24_1 numeric_0_24_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_24_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_24_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_24_1.symm

theorem orientation_0_25_0 : checkOrientation 0 (binaryDigits 25) 0 := by
  apply orientation_of_valid 0 25 0 candidate_0_25_0 numeric_0_25_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_25_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_25_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_25_0.symm

theorem orientation_0_25_1 : checkOrientation 0 (binaryDigits 25) 1 := by
  apply orientation_of_valid 0 25 1 candidate_0_25_1 numeric_0_25_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_25_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_25_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_25_1.symm

theorem orientation_0_26_0 : checkOrientation 0 (binaryDigits 26) 0 := by
  apply orientation_of_valid 0 26 0 candidate_0_26_0 numeric_0_26_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_26_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_26_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_26_0.symm

theorem orientation_0_26_1 : checkOrientation 0 (binaryDigits 26) 1 := by
  apply orientation_of_valid 0 26 1 candidate_0_26_1 numeric_0_26_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_26_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_26_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_26_1.symm

theorem orientation_0_27_0 : checkOrientation 0 (binaryDigits 27) 0 := by
  apply orientation_of_valid 0 27 0 candidate_0_27_0 numeric_0_27_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_27_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_27_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_27_0.symm

theorem orientation_0_27_1 : checkOrientation 0 (binaryDigits 27) 1 := by
  apply orientation_of_valid 0 27 1 candidate_0_27_1 numeric_0_27_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_27_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_27_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_27_1.symm

theorem orientation_0_28_0 : checkOrientation 0 (binaryDigits 28) 0 := by
  apply orientation_of_valid 0 28 0 candidate_0_28_0 numeric_0_28_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_28_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_28_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_28_0.symm

theorem orientation_0_28_1 : checkOrientation 0 (binaryDigits 28) 1 := by
  apply orientation_of_valid 0 28 1 candidate_0_28_1 numeric_0_28_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_28_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_28_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_28_1.symm

theorem orientation_0_29_0 : checkOrientation 0 (binaryDigits 29) 0 := by
  apply orientation_of_valid 0 29 0 candidate_0_29_0 numeric_0_29_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_29_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_29_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_29_0.symm

theorem orientation_0_29_1 : checkOrientation 0 (binaryDigits 29) 1 := by
  apply orientation_of_valid 0 29 1 candidate_0_29_1 numeric_0_29_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_29_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_29_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_29_1.symm

theorem orientation_0_30_0 : checkOrientation 0 (binaryDigits 30) 0 := by
  apply orientation_of_valid 0 30 0 candidate_0_30_0 numeric_0_30_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_30_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_30_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_30_0.symm

theorem orientation_0_30_1 : checkOrientation 0 (binaryDigits 30) 1 := by
  apply orientation_of_valid 0 30 1 candidate_0_30_1 numeric_0_30_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_30_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_30_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_30_1.symm

theorem orientation_0_31_0 : checkOrientation 0 (binaryDigits 31) 0 := by
  apply orientation_of_valid 0 31 0 candidate_0_31_0 numeric_0_31_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_31_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_31_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_31_0.symm

theorem orientation_0_31_1 : checkOrientation 0 (binaryDigits 31) 1 := by
  apply orientation_of_valid 0 31 1 candidate_0_31_1 numeric_0_31_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_31_1.start≤3) h)
  · intro _; exact Packed.cap_0_4_31_1.symm
  · intro _; exact Packed.cap_0_5_31_1.symm
theorem orientation_0_32_0 : checkOrientation 0 (binaryDigits 32) 0 := by
  apply orientation_of_valid 0 32 0 candidate_0_32_0 numeric_0_32_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_32_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_32_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_32_0.symm

theorem orientation_0_32_1 : checkOrientation 0 (binaryDigits 32) 1 := by
  apply orientation_of_valid 0 32 1 candidate_0_32_1 numeric_0_32_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_32_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_32_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_32_1.symm

theorem orientation_0_33_0 : checkOrientation 0 (binaryDigits 33) 0 := by
  apply orientation_of_valid 0 33 0 candidate_0_33_0 numeric_0_33_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_33_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_33_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_33_0.symm

theorem orientation_0_33_1 : checkOrientation 0 (binaryDigits 33) 1 := by
  apply orientation_of_valid 0 33 1 candidate_0_33_1 numeric_0_33_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_33_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_33_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_33_1.start≤5) h)

theorem orientation_0_34_0 : checkOrientation 0 (binaryDigits 34) 0 := by
  apply orientation_of_valid 0 34 0 candidate_0_34_0 numeric_0_34_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_34_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_34_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_34_0.symm

theorem orientation_0_34_1 : checkOrientation 0 (binaryDigits 34) 1 := by
  apply orientation_of_valid 0 34 1 candidate_0_34_1 numeric_0_34_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_34_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_34_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_34_1.symm

theorem orientation_0_35_0 : checkOrientation 0 (binaryDigits 35) 0 := by
  apply orientation_of_valid 0 35 0 candidate_0_35_0 numeric_0_35_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_35_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_35_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_35_0.symm

theorem orientation_0_35_1 : checkOrientation 0 (binaryDigits 35) 1 := by
  apply orientation_of_valid 0 35 1 candidate_0_35_1 numeric_0_35_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_35_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_35_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_35_1.symm

theorem orientation_0_36_0 : checkOrientation 0 (binaryDigits 36) 0 := by
  apply orientation_of_valid 0 36 0 candidate_0_36_0 numeric_0_36_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_36_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_36_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_36_0.symm

theorem orientation_0_36_1 : checkOrientation 0 (binaryDigits 36) 1 := by
  apply orientation_of_valid 0 36 1 candidate_0_36_1 numeric_0_36_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_36_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_36_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_36_1.symm

theorem orientation_0_37_0 : checkOrientation 0 (binaryDigits 37) 0 := by
  apply orientation_of_valid 0 37 0 candidate_0_37_0 numeric_0_37_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_37_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_37_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_37_0.start≤5) h)

theorem orientation_0_37_1 : checkOrientation 0 (binaryDigits 37) 1 := by
  apply orientation_of_valid 0 37 1 candidate_0_37_1 numeric_0_37_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_37_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_37_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_37_1.start≤5) h)

theorem orientation_0_38_0 : checkOrientation 0 (binaryDigits 38) 0 := by
  apply orientation_of_valid 0 38 0 candidate_0_38_0 numeric_0_38_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_38_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_38_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_38_0.symm

theorem orientation_0_38_1 : checkOrientation 0 (binaryDigits 38) 1 := by
  apply orientation_of_valid 0 38 1 candidate_0_38_1 numeric_0_38_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_38_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_38_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_38_1.symm

theorem orientation_0_39_0 : checkOrientation 0 (binaryDigits 39) 0 := by
  apply orientation_of_valid 0 39 0 candidate_0_39_0 numeric_0_39_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_39_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_39_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_39_0.symm

theorem orientation_0_39_1 : checkOrientation 0 (binaryDigits 39) 1 := by
  apply orientation_of_valid 0 39 1 candidate_0_39_1 numeric_0_39_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_39_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_39_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_39_1.symm

theorem orientation_0_40_0 : checkOrientation 0 (binaryDigits 40) 0 := by
  apply orientation_of_valid 0 40 0 candidate_0_40_0 numeric_0_40_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_40_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_40_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_40_0.start≤5) h)

theorem orientation_0_40_1 : checkOrientation 0 (binaryDigits 40) 1 := by
  apply orientation_of_valid 0 40 1 candidate_0_40_1 numeric_0_40_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_40_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_40_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_40_1.symm

theorem orientation_0_41_0 : checkOrientation 0 (binaryDigits 41) 0 := by
  apply orientation_of_valid 0 41 0 candidate_0_41_0 numeric_0_41_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_41_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_41_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_41_0.start≤5) h)

theorem orientation_0_41_1 : checkOrientation 0 (binaryDigits 41) 1 := by
  apply orientation_of_valid 0 41 1 candidate_0_41_1 numeric_0_41_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_41_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_41_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_41_1.start≤5) h)

theorem orientation_0_42_0 : checkOrientation 0 (binaryDigits 42) 0 := by
  apply orientation_of_valid 0 42 0 candidate_0_42_0 numeric_0_42_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_42_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_42_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_42_0.start≤5) h)

theorem orientation_0_42_1 : checkOrientation 0 (binaryDigits 42) 1 := by
  apply orientation_of_valid 0 42 1 candidate_0_42_1 numeric_0_42_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_42_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_42_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_42_1.start≤5) h)

theorem orientation_0_43_0 : checkOrientation 0 (binaryDigits 43) 0 := by
  apply orientation_of_valid 0 43 0 candidate_0_43_0 numeric_0_43_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_43_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_43_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_43_0.start≤5) h)

theorem orientation_0_43_1 : checkOrientation 0 (binaryDigits 43) 1 := by
  apply orientation_of_valid 0 43 1 candidate_0_43_1 numeric_0_43_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_43_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_43_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_43_1.start≤5) h)

theorem orientation_0_44_0 : checkOrientation 0 (binaryDigits 44) 0 := by
  apply orientation_of_valid 0 44 0 candidate_0_44_0 numeric_0_44_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_44_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_44_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_44_0.symm

theorem orientation_0_44_1 : checkOrientation 0 (binaryDigits 44) 1 := by
  apply orientation_of_valid 0 44 1 candidate_0_44_1 numeric_0_44_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_44_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_44_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_44_1.symm

theorem orientation_0_45_0 : checkOrientation 0 (binaryDigits 45) 0 := by
  apply orientation_of_valid 0 45 0 candidate_0_45_0 numeric_0_45_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_45_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_45_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_45_0.start≤5) h)

theorem orientation_0_45_1 : checkOrientation 0 (binaryDigits 45) 1 := by
  apply orientation_of_valid 0 45 1 candidate_0_45_1 numeric_0_45_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_45_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_45_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_45_1.start≤5) h)

theorem orientation_0_46_0 : checkOrientation 0 (binaryDigits 46) 0 := by
  apply orientation_of_valid 0 46 0 candidate_0_46_0 numeric_0_46_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_46_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_46_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_46_0.symm

theorem orientation_0_46_1 : checkOrientation 0 (binaryDigits 46) 1 := by
  apply orientation_of_valid 0 46 1 candidate_0_46_1 numeric_0_46_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_46_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_46_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_46_1.symm

theorem orientation_0_47_0 : checkOrientation 0 (binaryDigits 47) 0 := by
  apply orientation_of_valid 0 47 0 candidate_0_47_0 numeric_0_47_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_47_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_47_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_47_0.symm

theorem orientation_0_47_1 : checkOrientation 0 (binaryDigits 47) 1 := by
  apply orientation_of_valid 0 47 1 candidate_0_47_1 numeric_0_47_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_47_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_47_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_47_1.start≤5) h)
theorem orientation_0_48_0 : checkOrientation 0 (binaryDigits 48) 0 := by
  apply orientation_of_valid 0 48 0 candidate_0_48_0 numeric_0_48_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_48_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_48_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_48_0.symm

theorem orientation_0_48_1 : checkOrientation 0 (binaryDigits 48) 1 := by
  apply orientation_of_valid 0 48 1 candidate_0_48_1 numeric_0_48_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_48_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_48_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_48_1.symm

theorem orientation_0_49_0 : checkOrientation 0 (binaryDigits 49) 0 := by
  apply orientation_of_valid 0 49 0 candidate_0_49_0 numeric_0_49_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_49_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_49_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_49_0.symm

theorem orientation_0_49_1 : checkOrientation 0 (binaryDigits 49) 1 := by
  apply orientation_of_valid 0 49 1 candidate_0_49_1 numeric_0_49_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_49_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_49_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_49_1.symm

theorem orientation_0_50_0 : checkOrientation 0 (binaryDigits 50) 0 := by
  apply orientation_of_valid 0 50 0 candidate_0_50_0 numeric_0_50_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_50_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_50_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_50_0.symm

theorem orientation_0_50_1 : checkOrientation 0 (binaryDigits 50) 1 := by
  apply orientation_of_valid 0 50 1 candidate_0_50_1 numeric_0_50_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_50_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_50_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_50_1.symm

theorem orientation_0_51_0 : checkOrientation 0 (binaryDigits 51) 0 := by
  apply orientation_of_valid 0 51 0 candidate_0_51_0 numeric_0_51_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_51_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_51_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_51_0.symm

theorem orientation_0_51_1 : checkOrientation 0 (binaryDigits 51) 1 := by
  apply orientation_of_valid 0 51 1 candidate_0_51_1 numeric_0_51_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_51_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_51_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_51_1.symm

theorem orientation_0_52_0 : checkOrientation 0 (binaryDigits 52) 0 := by
  apply orientation_of_valid 0 52 0 candidate_0_52_0 numeric_0_52_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_52_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_52_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_52_0.symm

theorem orientation_0_52_1 : checkOrientation 0 (binaryDigits 52) 1 := by
  apply orientation_of_valid 0 52 1 candidate_0_52_1 numeric_0_52_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_52_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_52_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_52_1.symm

theorem orientation_0_53_0 : checkOrientation 0 (binaryDigits 53) 0 := by
  apply orientation_of_valid 0 53 0 candidate_0_53_0 numeric_0_53_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_53_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_53_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_53_0.start≤5) h)

theorem orientation_0_53_1 : checkOrientation 0 (binaryDigits 53) 1 := by
  apply orientation_of_valid 0 53 1 candidate_0_53_1 numeric_0_53_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_53_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_53_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_53_1.start≤5) h)

theorem orientation_0_54_0 : checkOrientation 0 (binaryDigits 54) 0 := by
  apply orientation_of_valid 0 54 0 candidate_0_54_0 numeric_0_54_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_54_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_54_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_54_0.symm

theorem orientation_0_54_1 : checkOrientation 0 (binaryDigits 54) 1 := by
  apply orientation_of_valid 0 54 1 candidate_0_54_1 numeric_0_54_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_54_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_54_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_54_1.symm

theorem orientation_0_55_0 : checkOrientation 0 (binaryDigits 55) 0 := by
  apply orientation_of_valid 0 55 0 candidate_0_55_0 numeric_0_55_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_55_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_55_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_55_0.symm

theorem orientation_0_55_1 : checkOrientation 0 (binaryDigits 55) 1 := by
  apply orientation_of_valid 0 55 1 candidate_0_55_1 numeric_0_55_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_55_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_55_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_55_1.symm

theorem orientation_0_56_0 : checkOrientation 0 (binaryDigits 56) 0 := by
  apply orientation_of_valid 0 56 0 candidate_0_56_0 numeric_0_56_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_56_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_56_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_56_0.symm

theorem orientation_0_56_1 : checkOrientation 0 (binaryDigits 56) 1 := by
  apply orientation_of_valid 0 56 1 candidate_0_56_1 numeric_0_56_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_56_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_56_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_56_1.symm

theorem orientation_0_57_0 : checkOrientation 0 (binaryDigits 57) 0 := by
  apply orientation_of_valid 0 57 0 candidate_0_57_0 numeric_0_57_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_57_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_57_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_57_0.symm

theorem orientation_0_57_1 : checkOrientation 0 (binaryDigits 57) 1 := by
  apply orientation_of_valid 0 57 1 candidate_0_57_1 numeric_0_57_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_57_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_57_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_57_1.symm

theorem orientation_0_58_0 : checkOrientation 0 (binaryDigits 58) 0 := by
  apply orientation_of_valid 0 58 0 candidate_0_58_0 numeric_0_58_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_58_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_58_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_58_0.symm

theorem orientation_0_58_1 : checkOrientation 0 (binaryDigits 58) 1 := by
  apply orientation_of_valid 0 58 1 candidate_0_58_1 numeric_0_58_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_58_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_58_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_58_1.symm

theorem orientation_0_59_0 : checkOrientation 0 (binaryDigits 59) 0 := by
  apply orientation_of_valid 0 59 0 candidate_0_59_0 numeric_0_59_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_59_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_59_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_59_0.symm

theorem orientation_0_59_1 : checkOrientation 0 (binaryDigits 59) 1 := by
  apply orientation_of_valid 0 59 1 candidate_0_59_1 numeric_0_59_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_59_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_59_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_59_1.symm

theorem orientation_0_60_0 : checkOrientation 0 (binaryDigits 60) 0 := by
  apply orientation_of_valid 0 60 0 candidate_0_60_0 numeric_0_60_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_60_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_60_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_60_0.symm

theorem orientation_0_60_1 : checkOrientation 0 (binaryDigits 60) 1 := by
  apply orientation_of_valid 0 60 1 candidate_0_60_1 numeric_0_60_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_60_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_60_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_60_1.symm

theorem orientation_0_61_0 : checkOrientation 0 (binaryDigits 61) 0 := by
  apply orientation_of_valid 0 61 0 candidate_0_61_0 numeric_0_61_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_61_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_61_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_61_0.symm

theorem orientation_0_61_1 : checkOrientation 0 (binaryDigits 61) 1 := by
  apply orientation_of_valid 0 61 1 candidate_0_61_1 numeric_0_61_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_61_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_61_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_61_1.start≤5) h)

theorem orientation_0_62_0 : checkOrientation 0 (binaryDigits 62) 0 := by
  apply orientation_of_valid 0 62 0 candidate_0_62_0 numeric_0_62_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_62_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_62_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_62_0.symm

theorem orientation_0_62_1 : checkOrientation 0 (binaryDigits 62) 1 := by
  apply orientation_of_valid 0 62 1 candidate_0_62_1 numeric_0_62_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_62_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_62_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_62_1.symm

theorem orientation_0_63_0 : checkOrientation 0 (binaryDigits 63) 0 := by
  apply orientation_of_valid 0 63 0 candidate_0_63_0 numeric_0_63_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_63_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_63_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_63_0.symm

theorem orientation_0_63_1 : checkOrientation 0 (binaryDigits 63) 1 := by
  apply orientation_of_valid 0 63 1 candidate_0_63_1 numeric_0_63_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_63_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_63_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_63_1.symm
theorem orientation_0_64_0 : checkOrientation 0 (binaryDigits 64) 0 := by
  apply orientation_of_valid 0 64 0 candidate_0_64_0 numeric_0_64_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_64_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_64_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_64_0.symm

theorem orientation_0_64_1 : checkOrientation 0 (binaryDigits 64) 1 := by
  apply orientation_of_valid 0 64 1 candidate_0_64_1 numeric_0_64_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_64_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_64_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_64_1.symm

theorem orientation_0_65_0 : checkOrientation 0 (binaryDigits 65) 0 := by
  apply orientation_of_valid 0 65 0 candidate_0_65_0 numeric_0_65_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_65_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_65_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_65_0.symm

theorem orientation_0_65_1 : checkOrientation 0 (binaryDigits 65) 1 := by
  apply orientation_of_valid 0 65 1 candidate_0_65_1 numeric_0_65_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_65_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_65_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_65_1.symm

theorem orientation_0_66_0 : checkOrientation 0 (binaryDigits 66) 0 := by
  apply orientation_of_valid 0 66 0 candidate_0_66_0 numeric_0_66_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_66_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_66_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_66_0.start≤5) h)

theorem orientation_0_66_1 : checkOrientation 0 (binaryDigits 66) 1 := by
  apply orientation_of_valid 0 66 1 candidate_0_66_1 numeric_0_66_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_66_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_66_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_66_1.symm

theorem orientation_0_67_0 : checkOrientation 0 (binaryDigits 67) 0 := by
  apply orientation_of_valid 0 67 0 candidate_0_67_0 numeric_0_67_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_67_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_67_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_67_0.symm

theorem orientation_0_67_1 : checkOrientation 0 (binaryDigits 67) 1 := by
  apply orientation_of_valid 0 67 1 candidate_0_67_1 numeric_0_67_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_67_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_67_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_67_1.symm

theorem orientation_0_68_0 : checkOrientation 0 (binaryDigits 68) 0 := by
  apply orientation_of_valid 0 68 0 candidate_0_68_0 numeric_0_68_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_68_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_68_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_68_0.symm

theorem orientation_0_68_1 : checkOrientation 0 (binaryDigits 68) 1 := by
  apply orientation_of_valid 0 68 1 candidate_0_68_1 numeric_0_68_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_68_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_68_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_68_1.symm

theorem orientation_0_69_0 : checkOrientation 0 (binaryDigits 69) 0 := by
  apply orientation_of_valid 0 69 0 candidate_0_69_0 numeric_0_69_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_69_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_69_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_69_0.symm

theorem orientation_0_69_1 : checkOrientation 0 (binaryDigits 69) 1 := by
  apply orientation_of_valid 0 69 1 candidate_0_69_1 numeric_0_69_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_69_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_69_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_69_1.symm

theorem orientation_0_70_0 : checkOrientation 0 (binaryDigits 70) 0 := by
  apply orientation_of_valid 0 70 0 candidate_0_70_0 numeric_0_70_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_70_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_70_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_70_0.symm

theorem orientation_0_70_1 : checkOrientation 0 (binaryDigits 70) 1 := by
  apply orientation_of_valid 0 70 1 candidate_0_70_1 numeric_0_70_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_70_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_70_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_70_1.symm

theorem orientation_0_71_0 : checkOrientation 0 (binaryDigits 71) 0 := by
  apply orientation_of_valid 0 71 0 candidate_0_71_0 numeric_0_71_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_71_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_71_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_71_0.symm

theorem orientation_0_71_1 : checkOrientation 0 (binaryDigits 71) 1 := by
  apply orientation_of_valid 0 71 1 candidate_0_71_1 numeric_0_71_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_71_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_71_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_71_1.symm

theorem orientation_0_72_0 : checkOrientation 0 (binaryDigits 72) 0 := by
  apply orientation_of_valid 0 72 0 candidate_0_72_0 numeric_0_72_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_72_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_72_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_72_0.symm

theorem orientation_0_72_1 : checkOrientation 0 (binaryDigits 72) 1 := by
  apply orientation_of_valid 0 72 1 candidate_0_72_1 numeric_0_72_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_72_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_72_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_72_1.symm

theorem orientation_0_73_0 : checkOrientation 0 (binaryDigits 73) 0 := by
  apply orientation_of_valid 0 73 0 candidate_0_73_0 numeric_0_73_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_73_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_73_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_73_0.symm

theorem orientation_0_73_1 : checkOrientation 0 (binaryDigits 73) 1 := by
  apply orientation_of_valid 0 73 1 candidate_0_73_1 numeric_0_73_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_73_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_73_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_73_1.symm

theorem orientation_0_74_0 : checkOrientation 0 (binaryDigits 74) 0 := by
  apply orientation_of_valid 0 74 0 candidate_0_74_0 numeric_0_74_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_74_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_74_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_74_0.start≤5) h)

theorem orientation_0_74_1 : checkOrientation 0 (binaryDigits 74) 1 := by
  apply orientation_of_valid 0 74 1 candidate_0_74_1 numeric_0_74_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_74_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_74_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_74_1.start≤5) h)

theorem orientation_0_75_0 : checkOrientation 0 (binaryDigits 75) 0 := by
  apply orientation_of_valid 0 75 0 candidate_0_75_0 numeric_0_75_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_75_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_75_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_75_0.symm

theorem orientation_0_75_1 : checkOrientation 0 (binaryDigits 75) 1 := by
  apply orientation_of_valid 0 75 1 candidate_0_75_1 numeric_0_75_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_75_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_75_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_75_1.symm

theorem orientation_0_76_0 : checkOrientation 0 (binaryDigits 76) 0 := by
  apply orientation_of_valid 0 76 0 candidate_0_76_0 numeric_0_76_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_76_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_76_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_76_0.symm

theorem orientation_0_76_1 : checkOrientation 0 (binaryDigits 76) 1 := by
  apply orientation_of_valid 0 76 1 candidate_0_76_1 numeric_0_76_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_76_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_76_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_76_1.symm

theorem orientation_0_77_0 : checkOrientation 0 (binaryDigits 77) 0 := by
  apply orientation_of_valid 0 77 0 candidate_0_77_0 numeric_0_77_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_77_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_77_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_77_0.symm

theorem orientation_0_77_1 : checkOrientation 0 (binaryDigits 77) 1 := by
  apply orientation_of_valid 0 77 1 candidate_0_77_1 numeric_0_77_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_77_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_77_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_77_1.symm

theorem orientation_0_78_0 : checkOrientation 0 (binaryDigits 78) 0 := by
  apply orientation_of_valid 0 78 0 candidate_0_78_0 numeric_0_78_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_78_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_78_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_78_0.symm

theorem orientation_0_78_1 : checkOrientation 0 (binaryDigits 78) 1 := by
  apply orientation_of_valid 0 78 1 candidate_0_78_1 numeric_0_78_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_78_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_78_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_78_1.symm

theorem orientation_0_79_0 : checkOrientation 0 (binaryDigits 79) 0 := by
  apply orientation_of_valid 0 79 0 candidate_0_79_0 numeric_0_79_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_79_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_79_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_79_0.symm

theorem orientation_0_79_1 : checkOrientation 0 (binaryDigits 79) 1 := by
  apply orientation_of_valid 0 79 1 candidate_0_79_1 numeric_0_79_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_79_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_79_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_79_1.symm
theorem orientation_0_80_0 : checkOrientation 0 (binaryDigits 80) 0 := by
  apply orientation_of_valid 0 80 0 candidate_0_80_0 numeric_0_80_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_80_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_80_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_80_0.start≤5) h)

theorem orientation_0_80_1 : checkOrientation 0 (binaryDigits 80) 1 := by
  apply orientation_of_valid 0 80 1 candidate_0_80_1 numeric_0_80_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_80_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_80_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_80_1.symm

theorem orientation_0_81_0 : checkOrientation 0 (binaryDigits 81) 0 := by
  apply orientation_of_valid 0 81 0 candidate_0_81_0 numeric_0_81_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_81_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_81_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_81_0.symm

theorem orientation_0_81_1 : checkOrientation 0 (binaryDigits 81) 1 := by
  apply orientation_of_valid 0 81 1 candidate_0_81_1 numeric_0_81_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_81_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_81_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_81_1.symm

theorem orientation_0_82_0 : checkOrientation 0 (binaryDigits 82) 0 := by
  apply orientation_of_valid 0 82 0 candidate_0_82_0 numeric_0_82_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_82_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_82_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_82_0.start≤5) h)

theorem orientation_0_82_1 : checkOrientation 0 (binaryDigits 82) 1 := by
  apply orientation_of_valid 0 82 1 candidate_0_82_1 numeric_0_82_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_82_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_82_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_82_1.start≤5) h)

theorem orientation_0_83_0 : checkOrientation 0 (binaryDigits 83) 0 := by
  apply orientation_of_valid 0 83 0 candidate_0_83_0 numeric_0_83_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_83_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_83_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_83_0.symm

theorem orientation_0_83_1 : checkOrientation 0 (binaryDigits 83) 1 := by
  apply orientation_of_valid 0 83 1 candidate_0_83_1 numeric_0_83_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_83_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_83_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_83_1.symm

theorem orientation_0_84_0 : checkOrientation 0 (binaryDigits 84) 0 := by
  apply orientation_of_valid 0 84 0 candidate_0_84_0 numeric_0_84_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_84_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_84_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_84_0.start≤5) h)

theorem orientation_0_84_1 : checkOrientation 0 (binaryDigits 84) 1 := by
  apply orientation_of_valid 0 84 1 candidate_0_84_1 numeric_0_84_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_84_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_84_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_84_1.start≤5) h)

theorem orientation_0_85_0 : checkOrientation 0 (binaryDigits 85) 0 := by
  apply orientation_of_valid 0 85 0 candidate_0_85_0 numeric_0_85_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_85_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_85_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_85_0.start≤5) h)

theorem orientation_0_85_1 : checkOrientation 0 (binaryDigits 85) 1 := by
  apply orientation_of_valid 0 85 1 candidate_0_85_1 numeric_0_85_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_85_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_85_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_85_1.start≤5) h)

theorem orientation_0_86_0 : checkOrientation 0 (binaryDigits 86) 0 := by
  apply orientation_of_valid 0 86 0 candidate_0_86_0 numeric_0_86_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_86_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_86_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_86_0.start≤5) h)

theorem orientation_0_86_1 : checkOrientation 0 (binaryDigits 86) 1 := by
  apply orientation_of_valid 0 86 1 candidate_0_86_1 numeric_0_86_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_86_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_86_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_86_1.start≤5) h)

theorem orientation_0_87_0 : checkOrientation 0 (binaryDigits 87) 0 := by
  apply orientation_of_valid 0 87 0 candidate_0_87_0 numeric_0_87_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_87_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_87_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_87_0.symm

theorem orientation_0_87_1 : checkOrientation 0 (binaryDigits 87) 1 := by
  apply orientation_of_valid 0 87 1 candidate_0_87_1 numeric_0_87_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_87_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_87_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_87_1.start≤5) h)

theorem orientation_0_88_0 : checkOrientation 0 (binaryDigits 88) 0 := by
  apply orientation_of_valid 0 88 0 candidate_0_88_0 numeric_0_88_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_88_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_88_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_88_0.symm

theorem orientation_0_88_1 : checkOrientation 0 (binaryDigits 88) 1 := by
  apply orientation_of_valid 0 88 1 candidate_0_88_1 numeric_0_88_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_88_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_88_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_88_1.symm

theorem orientation_0_89_0 : checkOrientation 0 (binaryDigits 89) 0 := by
  apply orientation_of_valid 0 89 0 candidate_0_89_0 numeric_0_89_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_89_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_89_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_89_0.symm

theorem orientation_0_89_1 : checkOrientation 0 (binaryDigits 89) 1 := by
  apply orientation_of_valid 0 89 1 candidate_0_89_1 numeric_0_89_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_89_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_89_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_89_1.symm

theorem orientation_0_90_0 : checkOrientation 0 (binaryDigits 90) 0 := by
  apply orientation_of_valid 0 90 0 candidate_0_90_0 numeric_0_90_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_90_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_90_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_90_0.start≤5) h)

theorem orientation_0_90_1 : checkOrientation 0 (binaryDigits 90) 1 := by
  apply orientation_of_valid 0 90 1 candidate_0_90_1 numeric_0_90_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_90_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_90_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_90_1.start≤5) h)

theorem orientation_0_91_0 : checkOrientation 0 (binaryDigits 91) 0 := by
  apply orientation_of_valid 0 91 0 candidate_0_91_0 numeric_0_91_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_91_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_91_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_91_0.symm

theorem orientation_0_91_1 : checkOrientation 0 (binaryDigits 91) 1 := by
  apply orientation_of_valid 0 91 1 candidate_0_91_1 numeric_0_91_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_91_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_91_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_91_1.symm

theorem orientation_0_92_0 : checkOrientation 0 (binaryDigits 92) 0 := by
  apply orientation_of_valid 0 92 0 candidate_0_92_0 numeric_0_92_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_92_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_92_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_92_0.symm

theorem orientation_0_92_1 : checkOrientation 0 (binaryDigits 92) 1 := by
  apply orientation_of_valid 0 92 1 candidate_0_92_1 numeric_0_92_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_92_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_92_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_92_1.symm

theorem orientation_0_93_0 : checkOrientation 0 (binaryDigits 93) 0 := by
  apply orientation_of_valid 0 93 0 candidate_0_93_0 numeric_0_93_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_93_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_93_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_93_0.symm

theorem orientation_0_93_1 : checkOrientation 0 (binaryDigits 93) 1 := by
  apply orientation_of_valid 0 93 1 candidate_0_93_1 numeric_0_93_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_93_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_93_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_93_1.symm

theorem orientation_0_94_0 : checkOrientation 0 (binaryDigits 94) 0 := by
  apply orientation_of_valid 0 94 0 candidate_0_94_0 numeric_0_94_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_94_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_94_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_94_0.start≤5) h)

theorem orientation_0_94_1 : checkOrientation 0 (binaryDigits 94) 1 := by
  apply orientation_of_valid 0 94 1 candidate_0_94_1 numeric_0_94_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_94_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_94_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_94_1.symm

theorem orientation_0_95_0 : checkOrientation 0 (binaryDigits 95) 0 := by
  apply orientation_of_valid 0 95 0 candidate_0_95_0 numeric_0_95_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_95_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_95_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_95_0.symm

theorem orientation_0_95_1 : checkOrientation 0 (binaryDigits 95) 1 := by
  apply orientation_of_valid 0 95 1 candidate_0_95_1 numeric_0_95_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_95_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_95_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_95_1.symm
theorem orientation_0_96_0 : checkOrientation 0 (binaryDigits 96) 0 := by
  apply orientation_of_valid 0 96 0 candidate_0_96_0 numeric_0_96_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_96_0.start≤3) h)
  · intro _; exact Packed.cap_0_4_96_0.symm
  · intro _; exact Packed.cap_0_5_96_0.symm

theorem orientation_0_96_1 : checkOrientation 0 (binaryDigits 96) 1 := by
  apply orientation_of_valid 0 96 1 candidate_0_96_1 numeric_0_96_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_96_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_96_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_96_1.symm

theorem orientation_0_97_0 : checkOrientation 0 (binaryDigits 97) 0 := by
  apply orientation_of_valid 0 97 0 candidate_0_97_0 numeric_0_97_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_97_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_97_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_97_0.symm

theorem orientation_0_97_1 : checkOrientation 0 (binaryDigits 97) 1 := by
  apply orientation_of_valid 0 97 1 candidate_0_97_1 numeric_0_97_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_97_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_97_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_97_1.symm

theorem orientation_0_98_0 : checkOrientation 0 (binaryDigits 98) 0 := by
  apply orientation_of_valid 0 98 0 candidate_0_98_0 numeric_0_98_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_98_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_98_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_98_0.symm

theorem orientation_0_98_1 : checkOrientation 0 (binaryDigits 98) 1 := by
  apply orientation_of_valid 0 98 1 candidate_0_98_1 numeric_0_98_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_98_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_98_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_98_1.symm

theorem orientation_0_99_0 : checkOrientation 0 (binaryDigits 99) 0 := by
  apply orientation_of_valid 0 99 0 candidate_0_99_0 numeric_0_99_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_99_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_99_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_99_0.symm

theorem orientation_0_99_1 : checkOrientation 0 (binaryDigits 99) 1 := by
  apply orientation_of_valid 0 99 1 candidate_0_99_1 numeric_0_99_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_99_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_99_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_99_1.symm

theorem orientation_0_100_0 : checkOrientation 0 (binaryDigits 100) 0 := by
  apply orientation_of_valid 0 100 0 candidate_0_100_0 numeric_0_100_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_100_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_100_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_100_0.symm

theorem orientation_0_100_1 : checkOrientation 0 (binaryDigits 100) 1 := by
  apply orientation_of_valid 0 100 1 candidate_0_100_1 numeric_0_100_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_100_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_100_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_100_1.symm

theorem orientation_0_101_0 : checkOrientation 0 (binaryDigits 101) 0 := by
  apply orientation_of_valid 0 101 0 candidate_0_101_0 numeric_0_101_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_101_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_101_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_101_0.symm

theorem orientation_0_101_1 : checkOrientation 0 (binaryDigits 101) 1 := by
  apply orientation_of_valid 0 101 1 candidate_0_101_1 numeric_0_101_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_101_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_101_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_101_1.symm

theorem orientation_0_102_0 : checkOrientation 0 (binaryDigits 102) 0 := by
  apply orientation_of_valid 0 102 0 candidate_0_102_0 numeric_0_102_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_102_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_102_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_102_0.symm

theorem orientation_0_102_1 : checkOrientation 0 (binaryDigits 102) 1 := by
  apply orientation_of_valid 0 102 1 candidate_0_102_1 numeric_0_102_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_102_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_102_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_102_1.symm

theorem orientation_0_103_0 : checkOrientation 0 (binaryDigits 103) 0 := by
  apply orientation_of_valid 0 103 0 candidate_0_103_0 numeric_0_103_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_103_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_103_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_103_0.symm

theorem orientation_0_103_1 : checkOrientation 0 (binaryDigits 103) 1 := by
  apply orientation_of_valid 0 103 1 candidate_0_103_1 numeric_0_103_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_103_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_103_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_103_1.symm

theorem orientation_0_104_0 : checkOrientation 0 (binaryDigits 104) 0 := by
  apply orientation_of_valid 0 104 0 candidate_0_104_0 numeric_0_104_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_104_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_104_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_104_0.symm

theorem orientation_0_104_1 : checkOrientation 0 (binaryDigits 104) 1 := by
  apply orientation_of_valid 0 104 1 candidate_0_104_1 numeric_0_104_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_104_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_104_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_104_1.symm

theorem orientation_0_105_0 : checkOrientation 0 (binaryDigits 105) 0 := by
  apply orientation_of_valid 0 105 0 candidate_0_105_0 numeric_0_105_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_105_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_105_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_105_0.symm

theorem orientation_0_105_1 : checkOrientation 0 (binaryDigits 105) 1 := by
  apply orientation_of_valid 0 105 1 candidate_0_105_1 numeric_0_105_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_105_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_105_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_105_1.symm

theorem orientation_0_106_0 : checkOrientation 0 (binaryDigits 106) 0 := by
  apply orientation_of_valid 0 106 0 candidate_0_106_0 numeric_0_106_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_106_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_106_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_106_0.start≤5) h)

theorem orientation_0_106_1 : checkOrientation 0 (binaryDigits 106) 1 := by
  apply orientation_of_valid 0 106 1 candidate_0_106_1 numeric_0_106_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_106_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_106_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_106_1.start≤5) h)

theorem orientation_0_107_0 : checkOrientation 0 (binaryDigits 107) 0 := by
  apply orientation_of_valid 0 107 0 candidate_0_107_0 numeric_0_107_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_107_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_107_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_107_0.symm

theorem orientation_0_107_1 : checkOrientation 0 (binaryDigits 107) 1 := by
  apply orientation_of_valid 0 107 1 candidate_0_107_1 numeric_0_107_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_107_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_107_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_107_1.start≤5) h)

theorem orientation_0_108_0 : checkOrientation 0 (binaryDigits 108) 0 := by
  apply orientation_of_valid 0 108 0 candidate_0_108_0 numeric_0_108_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_108_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_108_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_108_0.symm

theorem orientation_0_108_1 : checkOrientation 0 (binaryDigits 108) 1 := by
  apply orientation_of_valid 0 108 1 candidate_0_108_1 numeric_0_108_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_108_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_108_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_108_1.symm

theorem orientation_0_109_0 : checkOrientation 0 (binaryDigits 109) 0 := by
  apply orientation_of_valid 0 109 0 candidate_0_109_0 numeric_0_109_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_109_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_109_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_109_0.symm

theorem orientation_0_109_1 : checkOrientation 0 (binaryDigits 109) 1 := by
  apply orientation_of_valid 0 109 1 candidate_0_109_1 numeric_0_109_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_109_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_109_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_109_1.symm

theorem orientation_0_110_0 : checkOrientation 0 (binaryDigits 110) 0 := by
  apply orientation_of_valid 0 110 0 candidate_0_110_0 numeric_0_110_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_110_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_110_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_110_0.symm

theorem orientation_0_110_1 : checkOrientation 0 (binaryDigits 110) 1 := by
  apply orientation_of_valid 0 110 1 candidate_0_110_1 numeric_0_110_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_110_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_110_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_110_1.symm

theorem orientation_0_111_0 : checkOrientation 0 (binaryDigits 111) 0 := by
  apply orientation_of_valid 0 111 0 candidate_0_111_0 numeric_0_111_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_111_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_111_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_111_0.symm

theorem orientation_0_111_1 : checkOrientation 0 (binaryDigits 111) 1 := by
  apply orientation_of_valid 0 111 1 candidate_0_111_1 numeric_0_111_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_111_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_111_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_111_1.symm
theorem orientation_0_112_0 : checkOrientation 0 (binaryDigits 112) 0 := by
  apply orientation_of_valid 0 112 0 candidate_0_112_0 numeric_0_112_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_112_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_112_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_112_0.symm

theorem orientation_0_112_1 : checkOrientation 0 (binaryDigits 112) 1 := by
  apply orientation_of_valid 0 112 1 candidate_0_112_1 numeric_0_112_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_112_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_112_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_112_1.symm

theorem orientation_0_113_0 : checkOrientation 0 (binaryDigits 113) 0 := by
  apply orientation_of_valid 0 113 0 candidate_0_113_0 numeric_0_113_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_113_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_113_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_113_0.symm

theorem orientation_0_113_1 : checkOrientation 0 (binaryDigits 113) 1 := by
  apply orientation_of_valid 0 113 1 candidate_0_113_1 numeric_0_113_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_113_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_113_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_113_1.symm

theorem orientation_0_114_0 : checkOrientation 0 (binaryDigits 114) 0 := by
  apply orientation_of_valid 0 114 0 candidate_0_114_0 numeric_0_114_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_114_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_114_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_114_0.symm

theorem orientation_0_114_1 : checkOrientation 0 (binaryDigits 114) 1 := by
  apply orientation_of_valid 0 114 1 candidate_0_114_1 numeric_0_114_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_114_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_114_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_114_1.symm

theorem orientation_0_115_0 : checkOrientation 0 (binaryDigits 115) 0 := by
  apply orientation_of_valid 0 115 0 candidate_0_115_0 numeric_0_115_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_115_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_115_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_115_0.symm

theorem orientation_0_115_1 : checkOrientation 0 (binaryDigits 115) 1 := by
  apply orientation_of_valid 0 115 1 candidate_0_115_1 numeric_0_115_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_115_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_115_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_115_1.symm

theorem orientation_0_116_0 : checkOrientation 0 (binaryDigits 116) 0 := by
  apply orientation_of_valid 0 116 0 candidate_0_116_0 numeric_0_116_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_116_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_116_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_116_0.symm

theorem orientation_0_116_1 : checkOrientation 0 (binaryDigits 116) 1 := by
  apply orientation_of_valid 0 116 1 candidate_0_116_1 numeric_0_116_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_116_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_116_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_116_1.symm

theorem orientation_0_117_0 : checkOrientation 0 (binaryDigits 117) 0 := by
  apply orientation_of_valid 0 117 0 candidate_0_117_0 numeric_0_117_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_117_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_117_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_117_0.symm

theorem orientation_0_117_1 : checkOrientation 0 (binaryDigits 117) 1 := by
  apply orientation_of_valid 0 117 1 candidate_0_117_1 numeric_0_117_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_117_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_117_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_117_1.start≤5) h)

theorem orientation_0_118_0 : checkOrientation 0 (binaryDigits 118) 0 := by
  apply orientation_of_valid 0 118 0 candidate_0_118_0 numeric_0_118_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_118_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_118_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_118_0.symm

theorem orientation_0_118_1 : checkOrientation 0 (binaryDigits 118) 1 := by
  apply orientation_of_valid 0 118 1 candidate_0_118_1 numeric_0_118_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_118_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_118_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_118_1.symm

theorem orientation_0_119_0 : checkOrientation 0 (binaryDigits 119) 0 := by
  apply orientation_of_valid 0 119 0 candidate_0_119_0 numeric_0_119_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_119_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_119_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_119_0.symm

theorem orientation_0_119_1 : checkOrientation 0 (binaryDigits 119) 1 := by
  apply orientation_of_valid 0 119 1 candidate_0_119_1 numeric_0_119_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_119_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_119_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_119_1.symm

theorem orientation_0_120_0 : checkOrientation 0 (binaryDigits 120) 0 := by
  apply orientation_of_valid 0 120 0 candidate_0_120_0 numeric_0_120_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_120_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_120_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_120_0.symm

theorem orientation_0_120_1 : checkOrientation 0 (binaryDigits 120) 1 := by
  apply orientation_of_valid 0 120 1 candidate_0_120_1 numeric_0_120_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_120_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_120_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_120_1.symm

theorem orientation_0_121_0 : checkOrientation 0 (binaryDigits 121) 0 := by
  apply orientation_of_valid 0 121 0 candidate_0_121_0 numeric_0_121_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_121_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_121_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_121_0.symm

theorem orientation_0_121_1 : checkOrientation 0 (binaryDigits 121) 1 := by
  apply orientation_of_valid 0 121 1 candidate_0_121_1 numeric_0_121_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_121_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_121_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_121_1.symm

theorem orientation_0_122_0 : checkOrientation 0 (binaryDigits 122) 0 := by
  apply orientation_of_valid 0 122 0 candidate_0_122_0 numeric_0_122_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_122_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_122_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_122_0.start≤5) h)

theorem orientation_0_122_1 : checkOrientation 0 (binaryDigits 122) 1 := by
  apply orientation_of_valid 0 122 1 candidate_0_122_1 numeric_0_122_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_122_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_122_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_122_1.symm

theorem orientation_0_123_0 : checkOrientation 0 (binaryDigits 123) 0 := by
  apply orientation_of_valid 0 123 0 candidate_0_123_0 numeric_0_123_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_123_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_123_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_123_0.symm

theorem orientation_0_123_1 : checkOrientation 0 (binaryDigits 123) 1 := by
  apply orientation_of_valid 0 123 1 candidate_0_123_1 numeric_0_123_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_123_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_123_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_123_1.symm

theorem orientation_0_124_0 : checkOrientation 0 (binaryDigits 124) 0 := by
  apply orientation_of_valid 0 124 0 candidate_0_124_0 numeric_0_124_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_124_0.start≤3) h)
  · intro _; exact Packed.cap_0_4_124_0.symm
  · intro _; exact Packed.cap_0_5_124_0.symm

theorem orientation_0_124_1 : checkOrientation 0 (binaryDigits 124) 1 := by
  apply orientation_of_valid 0 124 1 candidate_0_124_1 numeric_0_124_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_124_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_124_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_124_1.symm

theorem orientation_0_125_0 : checkOrientation 0 (binaryDigits 125) 0 := by
  apply orientation_of_valid 0 125 0 candidate_0_125_0 numeric_0_125_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_125_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_125_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_125_0.symm

theorem orientation_0_125_1 : checkOrientation 0 (binaryDigits 125) 1 := by
  apply orientation_of_valid 0 125 1 candidate_0_125_1 numeric_0_125_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_125_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_125_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_125_1.symm

theorem orientation_0_126_0 : checkOrientation 0 (binaryDigits 126) 0 := by
  apply orientation_of_valid 0 126 0 candidate_0_126_0 numeric_0_126_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_126_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_126_0.start≤4) h)
  · intro _; exact Packed.cap_0_5_126_0.symm

theorem orientation_0_126_1 : checkOrientation 0 (binaryDigits 126) 1 := by
  apply orientation_of_valid 0 126 1 candidate_0_126_1 numeric_0_126_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_126_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_126_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_126_1.symm

theorem orientation_0_127_0 : checkOrientation 0 (binaryDigits 127) 0 := by
  apply orientation_of_valid 0 127 0 candidate_0_127_0 numeric_0_127_0
  · exact fun h => False.elim ((by decide : ¬candidate_0_127_0.start≤3) h)
  · intro _; exact Packed.cap_0_4_127_0.symm
  · intro _; exact Packed.cap_0_5_127_0.symm

theorem orientation_0_127_1 : checkOrientation 0 (binaryDigits 127) 1 := by
  apply orientation_of_valid 0 127 1 candidate_0_127_1 numeric_0_127_1
  · exact fun h => False.elim ((by decide : ¬candidate_0_127_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_0_127_1.start≤4) h)
  · intro _; exact Packed.cap_0_5_127_1.symm

theorem sectors_0 : sectors 0 := by
  apply sectors_of_orientations
  intro p z
  fin_cases p <;> fin_cases z
  · exact orientation_0_0_0
  · exact orientation_0_0_1
  · exact orientation_0_1_0
  · exact orientation_0_1_1
  · exact orientation_0_2_0
  · exact orientation_0_2_1
  · exact orientation_0_3_0
  · exact orientation_0_3_1
  · exact orientation_0_4_0
  · exact orientation_0_4_1
  · exact orientation_0_5_0
  · exact orientation_0_5_1
  · exact orientation_0_6_0
  · exact orientation_0_6_1
  · exact orientation_0_7_0
  · exact orientation_0_7_1
  · exact orientation_0_8_0
  · exact orientation_0_8_1
  · exact orientation_0_9_0
  · exact orientation_0_9_1
  · exact orientation_0_10_0
  · exact orientation_0_10_1
  · exact orientation_0_11_0
  · exact orientation_0_11_1
  · exact orientation_0_12_0
  · exact orientation_0_12_1
  · exact orientation_0_13_0
  · exact orientation_0_13_1
  · exact orientation_0_14_0
  · exact orientation_0_14_1
  · exact orientation_0_15_0
  · exact orientation_0_15_1
  · exact orientation_0_16_0
  · exact orientation_0_16_1
  · exact orientation_0_17_0
  · exact orientation_0_17_1
  · exact orientation_0_18_0
  · exact orientation_0_18_1
  · exact orientation_0_19_0
  · exact orientation_0_19_1
  · exact orientation_0_20_0
  · exact orientation_0_20_1
  · exact orientation_0_21_0
  · exact orientation_0_21_1
  · exact orientation_0_22_0
  · exact orientation_0_22_1
  · exact orientation_0_23_0
  · exact orientation_0_23_1
  · exact orientation_0_24_0
  · exact orientation_0_24_1
  · exact orientation_0_25_0
  · exact orientation_0_25_1
  · exact orientation_0_26_0
  · exact orientation_0_26_1
  · exact orientation_0_27_0
  · exact orientation_0_27_1
  · exact orientation_0_28_0
  · exact orientation_0_28_1
  · exact orientation_0_29_0
  · exact orientation_0_29_1
  · exact orientation_0_30_0
  · exact orientation_0_30_1
  · exact orientation_0_31_0
  · exact orientation_0_31_1
  · exact orientation_0_32_0
  · exact orientation_0_32_1
  · exact orientation_0_33_0
  · exact orientation_0_33_1
  · exact orientation_0_34_0
  · exact orientation_0_34_1
  · exact orientation_0_35_0
  · exact orientation_0_35_1
  · exact orientation_0_36_0
  · exact orientation_0_36_1
  · exact orientation_0_37_0
  · exact orientation_0_37_1
  · exact orientation_0_38_0
  · exact orientation_0_38_1
  · exact orientation_0_39_0
  · exact orientation_0_39_1
  · exact orientation_0_40_0
  · exact orientation_0_40_1
  · exact orientation_0_41_0
  · exact orientation_0_41_1
  · exact orientation_0_42_0
  · exact orientation_0_42_1
  · exact orientation_0_43_0
  · exact orientation_0_43_1
  · exact orientation_0_44_0
  · exact orientation_0_44_1
  · exact orientation_0_45_0
  · exact orientation_0_45_1
  · exact orientation_0_46_0
  · exact orientation_0_46_1
  · exact orientation_0_47_0
  · exact orientation_0_47_1
  · exact orientation_0_48_0
  · exact orientation_0_48_1
  · exact orientation_0_49_0
  · exact orientation_0_49_1
  · exact orientation_0_50_0
  · exact orientation_0_50_1
  · exact orientation_0_51_0
  · exact orientation_0_51_1
  · exact orientation_0_52_0
  · exact orientation_0_52_1
  · exact orientation_0_53_0
  · exact orientation_0_53_1
  · exact orientation_0_54_0
  · exact orientation_0_54_1
  · exact orientation_0_55_0
  · exact orientation_0_55_1
  · exact orientation_0_56_0
  · exact orientation_0_56_1
  · exact orientation_0_57_0
  · exact orientation_0_57_1
  · exact orientation_0_58_0
  · exact orientation_0_58_1
  · exact orientation_0_59_0
  · exact orientation_0_59_1
  · exact orientation_0_60_0
  · exact orientation_0_60_1
  · exact orientation_0_61_0
  · exact orientation_0_61_1
  · exact orientation_0_62_0
  · exact orientation_0_62_1
  · exact orientation_0_63_0
  · exact orientation_0_63_1
  · exact orientation_0_64_0
  · exact orientation_0_64_1
  · exact orientation_0_65_0
  · exact orientation_0_65_1
  · exact orientation_0_66_0
  · exact orientation_0_66_1
  · exact orientation_0_67_0
  · exact orientation_0_67_1
  · exact orientation_0_68_0
  · exact orientation_0_68_1
  · exact orientation_0_69_0
  · exact orientation_0_69_1
  · exact orientation_0_70_0
  · exact orientation_0_70_1
  · exact orientation_0_71_0
  · exact orientation_0_71_1
  · exact orientation_0_72_0
  · exact orientation_0_72_1
  · exact orientation_0_73_0
  · exact orientation_0_73_1
  · exact orientation_0_74_0
  · exact orientation_0_74_1
  · exact orientation_0_75_0
  · exact orientation_0_75_1
  · exact orientation_0_76_0
  · exact orientation_0_76_1
  · exact orientation_0_77_0
  · exact orientation_0_77_1
  · exact orientation_0_78_0
  · exact orientation_0_78_1
  · exact orientation_0_79_0
  · exact orientation_0_79_1
  · exact orientation_0_80_0
  · exact orientation_0_80_1
  · exact orientation_0_81_0
  · exact orientation_0_81_1
  · exact orientation_0_82_0
  · exact orientation_0_82_1
  · exact orientation_0_83_0
  · exact orientation_0_83_1
  · exact orientation_0_84_0
  · exact orientation_0_84_1
  · exact orientation_0_85_0
  · exact orientation_0_85_1
  · exact orientation_0_86_0
  · exact orientation_0_86_1
  · exact orientation_0_87_0
  · exact orientation_0_87_1
  · exact orientation_0_88_0
  · exact orientation_0_88_1
  · exact orientation_0_89_0
  · exact orientation_0_89_1
  · exact orientation_0_90_0
  · exact orientation_0_90_1
  · exact orientation_0_91_0
  · exact orientation_0_91_1
  · exact orientation_0_92_0
  · exact orientation_0_92_1
  · exact orientation_0_93_0
  · exact orientation_0_93_1
  · exact orientation_0_94_0
  · exact orientation_0_94_1
  · exact orientation_0_95_0
  · exact orientation_0_95_1
  · exact orientation_0_96_0
  · exact orientation_0_96_1
  · exact orientation_0_97_0
  · exact orientation_0_97_1
  · exact orientation_0_98_0
  · exact orientation_0_98_1
  · exact orientation_0_99_0
  · exact orientation_0_99_1
  · exact orientation_0_100_0
  · exact orientation_0_100_1
  · exact orientation_0_101_0
  · exact orientation_0_101_1
  · exact orientation_0_102_0
  · exact orientation_0_102_1
  · exact orientation_0_103_0
  · exact orientation_0_103_1
  · exact orientation_0_104_0
  · exact orientation_0_104_1
  · exact orientation_0_105_0
  · exact orientation_0_105_1
  · exact orientation_0_106_0
  · exact orientation_0_106_1
  · exact orientation_0_107_0
  · exact orientation_0_107_1
  · exact orientation_0_108_0
  · exact orientation_0_108_1
  · exact orientation_0_109_0
  · exact orientation_0_109_1
  · exact orientation_0_110_0
  · exact orientation_0_110_1
  · exact orientation_0_111_0
  · exact orientation_0_111_1
  · exact orientation_0_112_0
  · exact orientation_0_112_1
  · exact orientation_0_113_0
  · exact orientation_0_113_1
  · exact orientation_0_114_0
  · exact orientation_0_114_1
  · exact orientation_0_115_0
  · exact orientation_0_115_1
  · exact orientation_0_116_0
  · exact orientation_0_116_1
  · exact orientation_0_117_0
  · exact orientation_0_117_1
  · exact orientation_0_118_0
  · exact orientation_0_118_1
  · exact orientation_0_119_0
  · exact orientation_0_119_1
  · exact orientation_0_120_0
  · exact orientation_0_120_1
  · exact orientation_0_121_0
  · exact orientation_0_121_1
  · exact orientation_0_122_0
  · exact orientation_0_122_1
  · exact orientation_0_123_0
  · exact orientation_0_123_1
  · exact orientation_0_124_0
  · exact orientation_0_124_1
  · exact orientation_0_125_0
  · exact orientation_0_125_1
  · exact orientation_0_126_0
  · exact orientation_0_126_1
  · exact orientation_0_127_0
  · exact orientation_0_127_1

theorem local_0 (h : ℤ) (x : Shape) (m : ℕ) (hh : 0≤h) (hm : 19≤m) :
    0≤localMargin 0 h (shapeList x) m := local_of_sectors 0 capChecks0 sectors_0 h x m hh hm

end WangEight.Odd.Middle
