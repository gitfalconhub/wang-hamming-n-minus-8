import WangEight.OddMidPacked
import WangEight.OddCapProof1
import WangEight.OddMidNumeric1_0
import WangEight.OddSharedCaps0_1

namespace WangEight.Odd.Middle
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem orientation_1_0_0 : checkOrientation 1 (binaryDigits 0) 0 := by
  apply orientation_of_valid 1 0 0 candidate_1_0_0 numeric_1_0_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_0_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_0_0.symm
  · intro _; exact Packed.cap_1_5_0_0.symm

theorem orientation_1_0_1 : checkOrientation 1 (binaryDigits 0) 1 := by
  apply orientation_of_valid 1 0 1 candidate_1_0_1 numeric_1_0_1
  · intro _; exact Packed.cap_1_3_0_1.symm
  · intro _; exact Packed.cap_1_4_0_1.symm
  · intro _; exact Packed.cap_1_5_0_1.symm

theorem orientation_1_1_0 : checkOrientation 1 (binaryDigits 1) 0 := by
  apply orientation_of_valid 1 1 0 candidate_1_1_0 numeric_1_1_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_1_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_1_0.symm
  · intro _; exact Packed.cap_1_5_1_0.symm

theorem orientation_1_1_1 : checkOrientation 1 (binaryDigits 1) 1 := by
  apply orientation_of_valid 1 1 1 candidate_1_1_1 numeric_1_1_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_1_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_1_1.symm
  · intro _; exact Packed.cap_1_5_1_1.symm

theorem orientation_1_2_0 : checkOrientation 1 (binaryDigits 2) 0 := by
  apply orientation_of_valid 1 2 0 candidate_1_2_0 numeric_1_2_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_2_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_2_0.symm
  · intro _; exact Packed.cap_1_5_2_0.symm

theorem orientation_1_2_1 : checkOrientation 1 (binaryDigits 2) 1 := by
  apply orientation_of_valid 1 2 1 candidate_1_2_1 numeric_1_2_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_2_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_2_1.symm
  · intro _; exact Packed.cap_1_5_2_1.symm

theorem orientation_1_3_0 : checkOrientation 1 (binaryDigits 3) 0 := by
  apply orientation_of_valid 1 3 0 candidate_1_3_0 numeric_1_3_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_3_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_3_0.symm
  · intro _; exact Packed.cap_1_5_3_0.symm

theorem orientation_1_3_1 : checkOrientation 1 (binaryDigits 3) 1 := by
  apply orientation_of_valid 1 3 1 candidate_1_3_1 numeric_1_3_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_3_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_3_1.symm
  · intro _; exact Packed.cap_1_5_3_1.symm

theorem orientation_1_4_0 : checkOrientation 1 (binaryDigits 4) 0 := by
  apply orientation_of_valid 1 4 0 candidate_1_4_0 numeric_1_4_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_4_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_4_0.symm
  · intro _; exact Packed.cap_1_5_4_0.symm

theorem orientation_1_4_1 : checkOrientation 1 (binaryDigits 4) 1 := by
  apply orientation_of_valid 1 4 1 candidate_1_4_1 numeric_1_4_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_4_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_4_1.symm
  · intro _; exact Packed.cap_1_5_4_1.symm

theorem orientation_1_5_0 : checkOrientation 1 (binaryDigits 5) 0 := by
  apply orientation_of_valid 1 5 0 candidate_1_5_0 numeric_1_5_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_5_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_5_0.symm
  · intro _; exact Packed.cap_1_5_5_0.symm

theorem orientation_1_5_1 : checkOrientation 1 (binaryDigits 5) 1 := by
  apply orientation_of_valid 1 5 1 candidate_1_5_1 numeric_1_5_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_5_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_5_1.symm
  · intro _; exact Packed.cap_1_5_5_1.symm

theorem orientation_1_6_0 : checkOrientation 1 (binaryDigits 6) 0 := by
  apply orientation_of_valid 1 6 0 candidate_1_6_0 numeric_1_6_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_6_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_6_0.symm
  · intro _; exact Packed.cap_1_5_6_0.symm

theorem orientation_1_6_1 : checkOrientation 1 (binaryDigits 6) 1 := by
  apply orientation_of_valid 1 6 1 candidate_1_6_1 numeric_1_6_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_6_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_6_1.symm
  · intro _; exact Packed.cap_1_5_6_1.symm

theorem orientation_1_7_0 : checkOrientation 1 (binaryDigits 7) 0 := by
  apply orientation_of_valid 1 7 0 candidate_1_7_0 numeric_1_7_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_7_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_7_0.symm
  · intro _; exact Packed.cap_1_5_7_0.symm

theorem orientation_1_7_1 : checkOrientation 1 (binaryDigits 7) 1 := by
  apply orientation_of_valid 1 7 1 candidate_1_7_1 numeric_1_7_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_7_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_7_1.symm
  · intro _; exact Packed.cap_1_5_7_1.symm

theorem orientation_1_8_0 : checkOrientation 1 (binaryDigits 8) 0 := by
  apply orientation_of_valid 1 8 0 candidate_1_8_0 numeric_1_8_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_8_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_8_0.symm
  · intro _; exact Packed.cap_1_5_8_0.symm

theorem orientation_1_8_1 : checkOrientation 1 (binaryDigits 8) 1 := by
  apply orientation_of_valid 1 8 1 candidate_1_8_1 numeric_1_8_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_8_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_8_1.symm
  · intro _; exact Packed.cap_1_5_8_1.symm

theorem orientation_1_9_0 : checkOrientation 1 (binaryDigits 9) 0 := by
  apply orientation_of_valid 1 9 0 candidate_1_9_0 numeric_1_9_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_9_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_9_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_9_0.symm

theorem orientation_1_9_1 : checkOrientation 1 (binaryDigits 9) 1 := by
  apply orientation_of_valid 1 9 1 candidate_1_9_1 numeric_1_9_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_9_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_9_1.symm
  · intro _; exact Packed.cap_1_5_9_1.symm

theorem orientation_1_10_0 : checkOrientation 1 (binaryDigits 10) 0 := by
  apply orientation_of_valid 1 10 0 candidate_1_10_0 numeric_1_10_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_10_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_10_0.symm
  · intro _; exact Packed.cap_1_5_10_0.symm

theorem orientation_1_10_1 : checkOrientation 1 (binaryDigits 10) 1 := by
  apply orientation_of_valid 1 10 1 candidate_1_10_1 numeric_1_10_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_10_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_10_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_10_1.symm

theorem orientation_1_11_0 : checkOrientation 1 (binaryDigits 11) 0 := by
  apply orientation_of_valid 1 11 0 candidate_1_11_0 numeric_1_11_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_11_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_11_0.symm
  · intro _; exact Packed.cap_1_5_11_0.symm

theorem orientation_1_11_1 : checkOrientation 1 (binaryDigits 11) 1 := by
  apply orientation_of_valid 1 11 1 candidate_1_11_1 numeric_1_11_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_11_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_11_1.symm
  · intro _; exact Packed.cap_1_5_11_1.symm

theorem orientation_1_12_0 : checkOrientation 1 (binaryDigits 12) 0 := by
  apply orientation_of_valid 1 12 0 candidate_1_12_0 numeric_1_12_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_12_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_12_0.symm
  · intro _; exact Packed.cap_1_5_12_0.symm

theorem orientation_1_12_1 : checkOrientation 1 (binaryDigits 12) 1 := by
  apply orientation_of_valid 1 12 1 candidate_1_12_1 numeric_1_12_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_12_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_12_1.symm
  · intro _; exact Packed.cap_1_5_12_1.symm

theorem orientation_1_13_0 : checkOrientation 1 (binaryDigits 13) 0 := by
  apply orientation_of_valid 1 13 0 candidate_1_13_0 numeric_1_13_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_13_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_13_0.symm
  · intro _; exact Packed.cap_1_5_13_0.symm

theorem orientation_1_13_1 : checkOrientation 1 (binaryDigits 13) 1 := by
  apply orientation_of_valid 1 13 1 candidate_1_13_1 numeric_1_13_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_13_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_13_1.symm
  · intro _; exact Packed.cap_1_5_13_1.symm

theorem orientation_1_14_0 : checkOrientation 1 (binaryDigits 14) 0 := by
  apply orientation_of_valid 1 14 0 candidate_1_14_0 numeric_1_14_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_14_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_14_0.symm
  · intro _; exact Packed.cap_1_5_14_0.symm

theorem orientation_1_14_1 : checkOrientation 1 (binaryDigits 14) 1 := by
  apply orientation_of_valid 1 14 1 candidate_1_14_1 numeric_1_14_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_14_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_14_1.symm
  · intro _; exact Packed.cap_1_5_14_1.symm

theorem orientation_1_15_0 : checkOrientation 1 (binaryDigits 15) 0 := by
  apply orientation_of_valid 1 15 0 candidate_1_15_0 numeric_1_15_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_15_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_15_0.symm
  · intro _; exact Packed.cap_1_5_15_0.symm

theorem orientation_1_15_1 : checkOrientation 1 (binaryDigits 15) 1 := by
  apply orientation_of_valid 1 15 1 candidate_1_15_1 numeric_1_15_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_15_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_15_1.symm
  · intro _; exact Packed.cap_1_5_15_1.symm
theorem orientation_1_16_0 : checkOrientation 1 (binaryDigits 16) 0 := by
  apply orientation_of_valid 1 16 0 candidate_1_16_0 numeric_1_16_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_16_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_16_0.symm
  · intro _; exact Packed.cap_1_5_16_0.symm

theorem orientation_1_16_1 : checkOrientation 1 (binaryDigits 16) 1 := by
  apply orientation_of_valid 1 16 1 candidate_1_16_1 numeric_1_16_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_16_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_16_1.symm
  · intro _; exact Packed.cap_1_5_16_1.symm

theorem orientation_1_17_0 : checkOrientation 1 (binaryDigits 17) 0 := by
  apply orientation_of_valid 1 17 0 candidate_1_17_0 numeric_1_17_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_17_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_17_0.symm
  · intro _; exact Packed.cap_1_5_17_0.symm

theorem orientation_1_17_1 : checkOrientation 1 (binaryDigits 17) 1 := by
  apply orientation_of_valid 1 17 1 candidate_1_17_1 numeric_1_17_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_17_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_17_1.symm
  · intro _; exact Packed.cap_1_5_17_1.symm

theorem orientation_1_18_0 : checkOrientation 1 (binaryDigits 18) 0 := by
  apply orientation_of_valid 1 18 0 candidate_1_18_0 numeric_1_18_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_18_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_18_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_18_0.symm

theorem orientation_1_18_1 : checkOrientation 1 (binaryDigits 18) 1 := by
  apply orientation_of_valid 1 18 1 candidate_1_18_1 numeric_1_18_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_18_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_18_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_18_1.symm

theorem orientation_1_19_0 : checkOrientation 1 (binaryDigits 19) 0 := by
  apply orientation_of_valid 1 19 0 candidate_1_19_0 numeric_1_19_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_19_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_19_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_19_0.symm

theorem orientation_1_19_1 : checkOrientation 1 (binaryDigits 19) 1 := by
  apply orientation_of_valid 1 19 1 candidate_1_19_1 numeric_1_19_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_19_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_19_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_19_1.symm

theorem orientation_1_20_0 : checkOrientation 1 (binaryDigits 20) 0 := by
  apply orientation_of_valid 1 20 0 candidate_1_20_0 numeric_1_20_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_20_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_20_0.symm
  · intro _; exact Packed.cap_1_5_20_0.symm

theorem orientation_1_20_1 : checkOrientation 1 (binaryDigits 20) 1 := by
  apply orientation_of_valid 1 20 1 candidate_1_20_1 numeric_1_20_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_20_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_20_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_20_1.symm

theorem orientation_1_21_0 : checkOrientation 1 (binaryDigits 21) 0 := by
  apply orientation_of_valid 1 21 0 candidate_1_21_0 numeric_1_21_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_21_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_21_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_21_0.start≤5) h)

theorem orientation_1_21_1 : checkOrientation 1 (binaryDigits 21) 1 := by
  apply orientation_of_valid 1 21 1 candidate_1_21_1 numeric_1_21_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_21_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_21_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_21_1.start≤5) h)

theorem orientation_1_22_0 : checkOrientation 1 (binaryDigits 22) 0 := by
  apply orientation_of_valid 1 22 0 candidate_1_22_0 numeric_1_22_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_22_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_22_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_22_0.symm

theorem orientation_1_22_1 : checkOrientation 1 (binaryDigits 22) 1 := by
  apply orientation_of_valid 1 22 1 candidate_1_22_1 numeric_1_22_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_22_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_22_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_22_1.symm

theorem orientation_1_23_0 : checkOrientation 1 (binaryDigits 23) 0 := by
  apply orientation_of_valid 1 23 0 candidate_1_23_0 numeric_1_23_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_23_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_23_0.symm
  · intro _; exact Packed.cap_1_5_23_0.symm

theorem orientation_1_23_1 : checkOrientation 1 (binaryDigits 23) 1 := by
  apply orientation_of_valid 1 23 1 candidate_1_23_1 numeric_1_23_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_23_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_23_1.symm
  · intro _; exact Packed.cap_1_5_23_1.symm

theorem orientation_1_24_0 : checkOrientation 1 (binaryDigits 24) 0 := by
  apply orientation_of_valid 1 24 0 candidate_1_24_0 numeric_1_24_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_24_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_24_0.symm
  · intro _; exact Packed.cap_1_5_24_0.symm

theorem orientation_1_24_1 : checkOrientation 1 (binaryDigits 24) 1 := by
  apply orientation_of_valid 1 24 1 candidate_1_24_1 numeric_1_24_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_24_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_24_1.symm
  · intro _; exact Packed.cap_1_5_24_1.symm

theorem orientation_1_25_0 : checkOrientation 1 (binaryDigits 25) 0 := by
  apply orientation_of_valid 1 25 0 candidate_1_25_0 numeric_1_25_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_25_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_25_0.symm
  · intro _; exact Packed.cap_1_5_25_0.symm

theorem orientation_1_25_1 : checkOrientation 1 (binaryDigits 25) 1 := by
  apply orientation_of_valid 1 25 1 candidate_1_25_1 numeric_1_25_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_25_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_25_1.symm
  · intro _; exact Packed.cap_1_5_25_1.symm

theorem orientation_1_26_0 : checkOrientation 1 (binaryDigits 26) 0 := by
  apply orientation_of_valid 1 26 0 candidate_1_26_0 numeric_1_26_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_26_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_26_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_26_0.symm

theorem orientation_1_26_1 : checkOrientation 1 (binaryDigits 26) 1 := by
  apply orientation_of_valid 1 26 1 candidate_1_26_1 numeric_1_26_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_26_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_26_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_26_1.symm

theorem orientation_1_27_0 : checkOrientation 1 (binaryDigits 27) 0 := by
  apply orientation_of_valid 1 27 0 candidate_1_27_0 numeric_1_27_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_27_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_27_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_27_0.symm

theorem orientation_1_27_1 : checkOrientation 1 (binaryDigits 27) 1 := by
  apply orientation_of_valid 1 27 1 candidate_1_27_1 numeric_1_27_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_27_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_27_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_27_1.symm

theorem orientation_1_28_0 : checkOrientation 1 (binaryDigits 28) 0 := by
  apply orientation_of_valid 1 28 0 candidate_1_28_0 numeric_1_28_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_28_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_28_0.symm
  · intro _; exact Packed.cap_1_5_28_0.symm

theorem orientation_1_28_1 : checkOrientation 1 (binaryDigits 28) 1 := by
  apply orientation_of_valid 1 28 1 candidate_1_28_1 numeric_1_28_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_28_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_28_1.symm
  · intro _; exact Packed.cap_1_5_28_1.symm

theorem orientation_1_29_0 : checkOrientation 1 (binaryDigits 29) 0 := by
  apply orientation_of_valid 1 29 0 candidate_1_29_0 numeric_1_29_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_29_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_29_0.symm
  · intro _; exact Packed.cap_1_5_29_0.symm

theorem orientation_1_29_1 : checkOrientation 1 (binaryDigits 29) 1 := by
  apply orientation_of_valid 1 29 1 candidate_1_29_1 numeric_1_29_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_29_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_29_1.symm
  · intro _; exact Packed.cap_1_5_29_1.symm

theorem orientation_1_30_0 : checkOrientation 1 (binaryDigits 30) 0 := by
  apply orientation_of_valid 1 30 0 candidate_1_30_0 numeric_1_30_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_30_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_30_0.symm
  · intro _; exact Packed.cap_1_5_30_0.symm

theorem orientation_1_30_1 : checkOrientation 1 (binaryDigits 30) 1 := by
  apply orientation_of_valid 1 30 1 candidate_1_30_1 numeric_1_30_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_30_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_30_1.symm
  · intro _; exact Packed.cap_1_5_30_1.symm

theorem orientation_1_31_0 : checkOrientation 1 (binaryDigits 31) 0 := by
  apply orientation_of_valid 1 31 0 candidate_1_31_0 numeric_1_31_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_31_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_31_0.symm
  · intro _; exact Packed.cap_1_5_31_0.symm

theorem orientation_1_31_1 : checkOrientation 1 (binaryDigits 31) 1 := by
  apply orientation_of_valid 1 31 1 candidate_1_31_1 numeric_1_31_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_31_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_31_1.symm
  · intro _; exact Packed.cap_1_5_31_1.symm
theorem orientation_1_32_0 : checkOrientation 1 (binaryDigits 32) 0 := by
  apply orientation_of_valid 1 32 0 candidate_1_32_0 numeric_1_32_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_32_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_32_0.symm
  · intro _; exact Packed.cap_1_5_32_0.symm

theorem orientation_1_32_1 : checkOrientation 1 (binaryDigits 32) 1 := by
  apply orientation_of_valid 1 32 1 candidate_1_32_1 numeric_1_32_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_32_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_32_1.symm
  · intro _; exact Packed.cap_1_5_32_1.symm

theorem orientation_1_33_0 : checkOrientation 1 (binaryDigits 33) 0 := by
  apply orientation_of_valid 1 33 0 candidate_1_33_0 numeric_1_33_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_33_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_33_0.symm
  · intro _; exact Packed.cap_1_5_33_0.symm

theorem orientation_1_33_1 : checkOrientation 1 (binaryDigits 33) 1 := by
  apply orientation_of_valid 1 33 1 candidate_1_33_1 numeric_1_33_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_33_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_33_1.symm
  · intro _; exact Packed.cap_1_5_33_1.symm

theorem orientation_1_34_0 : checkOrientation 1 (binaryDigits 34) 0 := by
  apply orientation_of_valid 1 34 0 candidate_1_34_0 numeric_1_34_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_34_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_34_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_34_0.symm

theorem orientation_1_34_1 : checkOrientation 1 (binaryDigits 34) 1 := by
  apply orientation_of_valid 1 34 1 candidate_1_34_1 numeric_1_34_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_34_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_34_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_34_1.symm

theorem orientation_1_35_0 : checkOrientation 1 (binaryDigits 35) 0 := by
  apply orientation_of_valid 1 35 0 candidate_1_35_0 numeric_1_35_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_35_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_35_0.symm
  · intro _; exact Packed.cap_1_5_35_0.symm

theorem orientation_1_35_1 : checkOrientation 1 (binaryDigits 35) 1 := by
  apply orientation_of_valid 1 35 1 candidate_1_35_1 numeric_1_35_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_35_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_35_1.symm
  · intro _; exact Packed.cap_1_5_35_1.symm

theorem orientation_1_36_0 : checkOrientation 1 (binaryDigits 36) 0 := by
  apply orientation_of_valid 1 36 0 candidate_1_36_0 numeric_1_36_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_36_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_36_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_36_0.symm

theorem orientation_1_36_1 : checkOrientation 1 (binaryDigits 36) 1 := by
  apply orientation_of_valid 1 36 1 candidate_1_36_1 numeric_1_36_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_36_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_36_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_36_1.symm

theorem orientation_1_37_0 : checkOrientation 1 (binaryDigits 37) 0 := by
  apply orientation_of_valid 1 37 0 candidate_1_37_0 numeric_1_37_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_37_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_37_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_37_0.start≤5) h)

theorem orientation_1_37_1 : checkOrientation 1 (binaryDigits 37) 1 := by
  apply orientation_of_valid 1 37 1 candidate_1_37_1 numeric_1_37_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_37_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_37_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_37_1.start≤5) h)

theorem orientation_1_38_0 : checkOrientation 1 (binaryDigits 38) 0 := by
  apply orientation_of_valid 1 38 0 candidate_1_38_0 numeric_1_38_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_38_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_38_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_38_0.symm

theorem orientation_1_38_1 : checkOrientation 1 (binaryDigits 38) 1 := by
  apply orientation_of_valid 1 38 1 candidate_1_38_1 numeric_1_38_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_38_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_38_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_38_1.symm

theorem orientation_1_39_0 : checkOrientation 1 (binaryDigits 39) 0 := by
  apply orientation_of_valid 1 39 0 candidate_1_39_0 numeric_1_39_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_39_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_39_0.symm
  · intro _; exact Packed.cap_1_5_39_0.symm

theorem orientation_1_39_1 : checkOrientation 1 (binaryDigits 39) 1 := by
  apply orientation_of_valid 1 39 1 candidate_1_39_1 numeric_1_39_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_39_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_39_1.symm
  · intro _; exact Packed.cap_1_5_39_1.symm

theorem orientation_1_40_0 : checkOrientation 1 (binaryDigits 40) 0 := by
  apply orientation_of_valid 1 40 0 candidate_1_40_0 numeric_1_40_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_40_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_40_0.symm
  · intro _; exact Packed.cap_1_5_40_0.symm

theorem orientation_1_40_1 : checkOrientation 1 (binaryDigits 40) 1 := by
  apply orientation_of_valid 1 40 1 candidate_1_40_1 numeric_1_40_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_40_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_40_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_40_1.symm

theorem orientation_1_41_0 : checkOrientation 1 (binaryDigits 41) 0 := by
  apply orientation_of_valid 1 41 0 candidate_1_41_0 numeric_1_41_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_41_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_41_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_41_0.start≤5) h)

theorem orientation_1_41_1 : checkOrientation 1 (binaryDigits 41) 1 := by
  apply orientation_of_valid 1 41 1 candidate_1_41_1 numeric_1_41_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_41_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_41_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_41_1.start≤5) h)

theorem orientation_1_42_0 : checkOrientation 1 (binaryDigits 42) 0 := by
  apply orientation_of_valid 1 42 0 candidate_1_42_0 numeric_1_42_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_42_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_42_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_42_0.start≤5) h)

theorem orientation_1_42_1 : checkOrientation 1 (binaryDigits 42) 1 := by
  apply orientation_of_valid 1 42 1 candidate_1_42_1 numeric_1_42_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_42_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_42_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_42_1.start≤5) h)

theorem orientation_1_43_0 : checkOrientation 1 (binaryDigits 43) 0 := by
  apply orientation_of_valid 1 43 0 candidate_1_43_0 numeric_1_43_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_43_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_43_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_43_0.start≤5) h)

theorem orientation_1_43_1 : checkOrientation 1 (binaryDigits 43) 1 := by
  apply orientation_of_valid 1 43 1 candidate_1_43_1 numeric_1_43_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_43_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_43_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_43_1.start≤5) h)

theorem orientation_1_44_0 : checkOrientation 1 (binaryDigits 44) 0 := by
  apply orientation_of_valid 1 44 0 candidate_1_44_0 numeric_1_44_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_44_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_44_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_44_0.symm

theorem orientation_1_44_1 : checkOrientation 1 (binaryDigits 44) 1 := by
  apply orientation_of_valid 1 44 1 candidate_1_44_1 numeric_1_44_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_44_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_44_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_44_1.symm

theorem orientation_1_45_0 : checkOrientation 1 (binaryDigits 45) 0 := by
  apply orientation_of_valid 1 45 0 candidate_1_45_0 numeric_1_45_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_45_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_45_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_45_0.start≤5) h)

theorem orientation_1_45_1 : checkOrientation 1 (binaryDigits 45) 1 := by
  apply orientation_of_valid 1 45 1 candidate_1_45_1 numeric_1_45_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_45_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_45_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_45_1.start≤5) h)

theorem orientation_1_46_0 : checkOrientation 1 (binaryDigits 46) 0 := by
  apply orientation_of_valid 1 46 0 candidate_1_46_0 numeric_1_46_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_46_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_46_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_46_0.symm

theorem orientation_1_46_1 : checkOrientation 1 (binaryDigits 46) 1 := by
  apply orientation_of_valid 1 46 1 candidate_1_46_1 numeric_1_46_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_46_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_46_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_46_1.symm

theorem orientation_1_47_0 : checkOrientation 1 (binaryDigits 47) 0 := by
  apply orientation_of_valid 1 47 0 candidate_1_47_0 numeric_1_47_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_47_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_47_0.symm
  · intro _; exact Packed.cap_1_5_47_0.symm

theorem orientation_1_47_1 : checkOrientation 1 (binaryDigits 47) 1 := by
  apply orientation_of_valid 1 47 1 candidate_1_47_1 numeric_1_47_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_47_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_47_1.symm
  · intro _; exact Packed.cap_1_5_47_1.symm
theorem orientation_1_48_0 : checkOrientation 1 (binaryDigits 48) 0 := by
  apply orientation_of_valid 1 48 0 candidate_1_48_0 numeric_1_48_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_48_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_48_0.symm
  · intro _; exact Packed.cap_1_5_48_0.symm

theorem orientation_1_48_1 : checkOrientation 1 (binaryDigits 48) 1 := by
  apply orientation_of_valid 1 48 1 candidate_1_48_1 numeric_1_48_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_48_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_48_1.symm
  · intro _; exact Packed.cap_1_5_48_1.symm

theorem orientation_1_49_0 : checkOrientation 1 (binaryDigits 49) 0 := by
  apply orientation_of_valid 1 49 0 candidate_1_49_0 numeric_1_49_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_49_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_49_0.symm
  · intro _; exact Packed.cap_1_5_49_0.symm

theorem orientation_1_49_1 : checkOrientation 1 (binaryDigits 49) 1 := by
  apply orientation_of_valid 1 49 1 candidate_1_49_1 numeric_1_49_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_49_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_49_1.symm
  · intro _; exact Packed.cap_1_5_49_1.symm

theorem orientation_1_50_0 : checkOrientation 1 (binaryDigits 50) 0 := by
  apply orientation_of_valid 1 50 0 candidate_1_50_0 numeric_1_50_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_50_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_50_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_50_0.symm

theorem orientation_1_50_1 : checkOrientation 1 (binaryDigits 50) 1 := by
  apply orientation_of_valid 1 50 1 candidate_1_50_1 numeric_1_50_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_50_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_50_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_50_1.symm

theorem orientation_1_51_0 : checkOrientation 1 (binaryDigits 51) 0 := by
  apply orientation_of_valid 1 51 0 candidate_1_51_0 numeric_1_51_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_51_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_51_0.symm
  · intro _; exact Packed.cap_1_5_51_0.symm

theorem orientation_1_51_1 : checkOrientation 1 (binaryDigits 51) 1 := by
  apply orientation_of_valid 1 51 1 candidate_1_51_1 numeric_1_51_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_51_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_51_1.symm
  · intro _; exact Packed.cap_1_5_51_1.symm

theorem orientation_1_52_0 : checkOrientation 1 (binaryDigits 52) 0 := by
  apply orientation_of_valid 1 52 0 candidate_1_52_0 numeric_1_52_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_52_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_52_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_52_0.symm

theorem orientation_1_52_1 : checkOrientation 1 (binaryDigits 52) 1 := by
  apply orientation_of_valid 1 52 1 candidate_1_52_1 numeric_1_52_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_52_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_52_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_52_1.symm

theorem orientation_1_53_0 : checkOrientation 1 (binaryDigits 53) 0 := by
  apply orientation_of_valid 1 53 0 candidate_1_53_0 numeric_1_53_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_53_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_53_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_53_0.start≤5) h)

theorem orientation_1_53_1 : checkOrientation 1 (binaryDigits 53) 1 := by
  apply orientation_of_valid 1 53 1 candidate_1_53_1 numeric_1_53_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_53_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_53_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_53_1.start≤5) h)

theorem orientation_1_54_0 : checkOrientation 1 (binaryDigits 54) 0 := by
  apply orientation_of_valid 1 54 0 candidate_1_54_0 numeric_1_54_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_54_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_54_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_54_0.symm

theorem orientation_1_54_1 : checkOrientation 1 (binaryDigits 54) 1 := by
  apply orientation_of_valid 1 54 1 candidate_1_54_1 numeric_1_54_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_54_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_54_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_54_1.symm

theorem orientation_1_55_0 : checkOrientation 1 (binaryDigits 55) 0 := by
  apply orientation_of_valid 1 55 0 candidate_1_55_0 numeric_1_55_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_55_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_55_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_55_0.symm

theorem orientation_1_55_1 : checkOrientation 1 (binaryDigits 55) 1 := by
  apply orientation_of_valid 1 55 1 candidate_1_55_1 numeric_1_55_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_55_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_55_1.symm
  · intro _; exact Packed.cap_1_5_55_1.symm

theorem orientation_1_56_0 : checkOrientation 1 (binaryDigits 56) 0 := by
  apply orientation_of_valid 1 56 0 candidate_1_56_0 numeric_1_56_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_56_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_56_0.symm
  · intro _; exact Packed.cap_1_5_56_0.symm

theorem orientation_1_56_1 : checkOrientation 1 (binaryDigits 56) 1 := by
  apply orientation_of_valid 1 56 1 candidate_1_56_1 numeric_1_56_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_56_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_56_1.symm
  · intro _; exact Packed.cap_1_5_56_1.symm

theorem orientation_1_57_0 : checkOrientation 1 (binaryDigits 57) 0 := by
  apply orientation_of_valid 1 57 0 candidate_1_57_0 numeric_1_57_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_57_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_57_0.symm
  · intro _; exact Packed.cap_1_5_57_0.symm

theorem orientation_1_57_1 : checkOrientation 1 (binaryDigits 57) 1 := by
  apply orientation_of_valid 1 57 1 candidate_1_57_1 numeric_1_57_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_57_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_57_1.symm
  · intro _; exact Packed.cap_1_5_57_1.symm

theorem orientation_1_58_0 : checkOrientation 1 (binaryDigits 58) 0 := by
  apply orientation_of_valid 1 58 0 candidate_1_58_0 numeric_1_58_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_58_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_58_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_58_0.symm

theorem orientation_1_58_1 : checkOrientation 1 (binaryDigits 58) 1 := by
  apply orientation_of_valid 1 58 1 candidate_1_58_1 numeric_1_58_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_58_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_58_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_58_1.symm

theorem orientation_1_59_0 : checkOrientation 1 (binaryDigits 59) 0 := by
  apply orientation_of_valid 1 59 0 candidate_1_59_0 numeric_1_59_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_59_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_59_0.symm
  · intro _; exact Packed.cap_1_5_59_0.symm

theorem orientation_1_59_1 : checkOrientation 1 (binaryDigits 59) 1 := by
  apply orientation_of_valid 1 59 1 candidate_1_59_1 numeric_1_59_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_59_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_59_1.symm
  · intro _; exact Packed.cap_1_5_59_1.symm

theorem orientation_1_60_0 : checkOrientation 1 (binaryDigits 60) 0 := by
  apply orientation_of_valid 1 60 0 candidate_1_60_0 numeric_1_60_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_60_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_60_0.symm
  · intro _; exact Packed.cap_1_5_60_0.symm

theorem orientation_1_60_1 : checkOrientation 1 (binaryDigits 60) 1 := by
  apply orientation_of_valid 1 60 1 candidate_1_60_1 numeric_1_60_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_60_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_60_1.symm
  · intro _; exact Packed.cap_1_5_60_1.symm

theorem orientation_1_61_0 : checkOrientation 1 (binaryDigits 61) 0 := by
  apply orientation_of_valid 1 61 0 candidate_1_61_0 numeric_1_61_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_61_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_61_0.symm
  · intro _; exact Packed.cap_1_5_61_0.symm

theorem orientation_1_61_1 : checkOrientation 1 (binaryDigits 61) 1 := by
  apply orientation_of_valid 1 61 1 candidate_1_61_1 numeric_1_61_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_61_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_61_1.symm
  · intro _; exact Packed.cap_1_5_61_1.symm

theorem orientation_1_62_0 : checkOrientation 1 (binaryDigits 62) 0 := by
  apply orientation_of_valid 1 62 0 candidate_1_62_0 numeric_1_62_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_62_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_62_0.symm
  · intro _; exact Packed.cap_1_5_62_0.symm

theorem orientation_1_62_1 : checkOrientation 1 (binaryDigits 62) 1 := by
  apply orientation_of_valid 1 62 1 candidate_1_62_1 numeric_1_62_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_62_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_62_1.symm
  · intro _; exact Packed.cap_1_5_62_1.symm

theorem orientation_1_63_0 : checkOrientation 1 (binaryDigits 63) 0 := by
  apply orientation_of_valid 1 63 0 candidate_1_63_0 numeric_1_63_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_63_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_63_0.symm
  · intro _; exact Packed.cap_1_5_63_0.symm

theorem orientation_1_63_1 : checkOrientation 1 (binaryDigits 63) 1 := by
  apply orientation_of_valid 1 63 1 candidate_1_63_1 numeric_1_63_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_63_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_63_1.symm
  · intro _; exact Packed.cap_1_5_63_1.symm
theorem orientation_1_64_0 : checkOrientation 1 (binaryDigits 64) 0 := by
  apply orientation_of_valid 1 64 0 candidate_1_64_0 numeric_1_64_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_64_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_64_0.symm
  · intro _; exact Packed.cap_1_5_64_0.symm

theorem orientation_1_64_1 : checkOrientation 1 (binaryDigits 64) 1 := by
  apply orientation_of_valid 1 64 1 candidate_1_64_1 numeric_1_64_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_64_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_64_1.symm
  · intro _; exact Packed.cap_1_5_64_1.symm

theorem orientation_1_65_0 : checkOrientation 1 (binaryDigits 65) 0 := by
  apply orientation_of_valid 1 65 0 candidate_1_65_0 numeric_1_65_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_65_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_65_0.symm
  · intro _; exact Packed.cap_1_5_65_0.symm

theorem orientation_1_65_1 : checkOrientation 1 (binaryDigits 65) 1 := by
  apply orientation_of_valid 1 65 1 candidate_1_65_1 numeric_1_65_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_65_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_65_1.symm
  · intro _; exact Packed.cap_1_5_65_1.symm

theorem orientation_1_66_0 : checkOrientation 1 (binaryDigits 66) 0 := by
  apply orientation_of_valid 1 66 0 candidate_1_66_0 numeric_1_66_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_66_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_66_0.symm
  · intro _; exact Packed.cap_1_5_66_0.symm

theorem orientation_1_66_1 : checkOrientation 1 (binaryDigits 66) 1 := by
  apply orientation_of_valid 1 66 1 candidate_1_66_1 numeric_1_66_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_66_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_66_1.symm
  · intro _; exact Packed.cap_1_5_66_1.symm

theorem orientation_1_67_0 : checkOrientation 1 (binaryDigits 67) 0 := by
  apply orientation_of_valid 1 67 0 candidate_1_67_0 numeric_1_67_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_67_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_67_0.symm
  · intro _; exact Packed.cap_1_5_67_0.symm

theorem orientation_1_67_1 : checkOrientation 1 (binaryDigits 67) 1 := by
  apply orientation_of_valid 1 67 1 candidate_1_67_1 numeric_1_67_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_67_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_67_1.symm
  · intro _; exact Packed.cap_1_5_67_1.symm

theorem orientation_1_68_0 : checkOrientation 1 (binaryDigits 68) 0 := by
  apply orientation_of_valid 1 68 0 candidate_1_68_0 numeric_1_68_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_68_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_68_0.symm
  · intro _; exact Packed.cap_1_5_68_0.symm

theorem orientation_1_68_1 : checkOrientation 1 (binaryDigits 68) 1 := by
  apply orientation_of_valid 1 68 1 candidate_1_68_1 numeric_1_68_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_68_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_68_1.symm
  · intro _; exact Packed.cap_1_5_68_1.symm

theorem orientation_1_69_0 : checkOrientation 1 (binaryDigits 69) 0 := by
  apply orientation_of_valid 1 69 0 candidate_1_69_0 numeric_1_69_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_69_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_69_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_69_0.symm

theorem orientation_1_69_1 : checkOrientation 1 (binaryDigits 69) 1 := by
  apply orientation_of_valid 1 69 1 candidate_1_69_1 numeric_1_69_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_69_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_69_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_69_1.symm

theorem orientation_1_70_0 : checkOrientation 1 (binaryDigits 70) 0 := by
  apply orientation_of_valid 1 70 0 candidate_1_70_0 numeric_1_70_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_70_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_70_0.symm
  · intro _; exact Packed.cap_1_5_70_0.symm

theorem orientation_1_70_1 : checkOrientation 1 (binaryDigits 70) 1 := by
  apply orientation_of_valid 1 70 1 candidate_1_70_1 numeric_1_70_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_70_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_70_1.symm
  · intro _; exact Packed.cap_1_5_70_1.symm

theorem orientation_1_71_0 : checkOrientation 1 (binaryDigits 71) 0 := by
  apply orientation_of_valid 1 71 0 candidate_1_71_0 numeric_1_71_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_71_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_71_0.symm
  · intro _; exact Packed.cap_1_5_71_0.symm

theorem orientation_1_71_1 : checkOrientation 1 (binaryDigits 71) 1 := by
  apply orientation_of_valid 1 71 1 candidate_1_71_1 numeric_1_71_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_71_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_71_1.symm
  · intro _; exact Packed.cap_1_5_71_1.symm

theorem orientation_1_72_0 : checkOrientation 1 (binaryDigits 72) 0 := by
  apply orientation_of_valid 1 72 0 candidate_1_72_0 numeric_1_72_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_72_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_72_0.symm
  · intro _; exact Packed.cap_1_5_72_0.symm

theorem orientation_1_72_1 : checkOrientation 1 (binaryDigits 72) 1 := by
  apply orientation_of_valid 1 72 1 candidate_1_72_1 numeric_1_72_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_72_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_72_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_72_1.symm

theorem orientation_1_73_0 : checkOrientation 1 (binaryDigits 73) 0 := by
  apply orientation_of_valid 1 73 0 candidate_1_73_0 numeric_1_73_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_73_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_73_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_73_0.symm

theorem orientation_1_73_1 : checkOrientation 1 (binaryDigits 73) 1 := by
  apply orientation_of_valid 1 73 1 candidate_1_73_1 numeric_1_73_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_73_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_73_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_73_1.symm

theorem orientation_1_74_0 : checkOrientation 1 (binaryDigits 74) 0 := by
  apply orientation_of_valid 1 74 0 candidate_1_74_0 numeric_1_74_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_74_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_74_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_74_0.start≤5) h)

theorem orientation_1_74_1 : checkOrientation 1 (binaryDigits 74) 1 := by
  apply orientation_of_valid 1 74 1 candidate_1_74_1 numeric_1_74_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_74_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_74_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_74_1.start≤5) h)

theorem orientation_1_75_0 : checkOrientation 1 (binaryDigits 75) 0 := by
  apply orientation_of_valid 1 75 0 candidate_1_75_0 numeric_1_75_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_75_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_75_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_75_0.symm

theorem orientation_1_75_1 : checkOrientation 1 (binaryDigits 75) 1 := by
  apply orientation_of_valid 1 75 1 candidate_1_75_1 numeric_1_75_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_75_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_75_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_75_1.symm

theorem orientation_1_76_0 : checkOrientation 1 (binaryDigits 76) 0 := by
  apply orientation_of_valid 1 76 0 candidate_1_76_0 numeric_1_76_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_76_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_76_0.symm
  · intro _; exact Packed.cap_1_5_76_0.symm

theorem orientation_1_76_1 : checkOrientation 1 (binaryDigits 76) 1 := by
  apply orientation_of_valid 1 76 1 candidate_1_76_1 numeric_1_76_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_76_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_76_1.symm
  · intro _; exact Packed.cap_1_5_76_1.symm

theorem orientation_1_77_0 : checkOrientation 1 (binaryDigits 77) 0 := by
  apply orientation_of_valid 1 77 0 candidate_1_77_0 numeric_1_77_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_77_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_77_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_77_0.symm

theorem orientation_1_77_1 : checkOrientation 1 (binaryDigits 77) 1 := by
  apply orientation_of_valid 1 77 1 candidate_1_77_1 numeric_1_77_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_77_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_77_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_77_1.symm

theorem orientation_1_78_0 : checkOrientation 1 (binaryDigits 78) 0 := by
  apply orientation_of_valid 1 78 0 candidate_1_78_0 numeric_1_78_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_78_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_78_0.symm
  · intro _; exact Packed.cap_1_5_78_0.symm

theorem orientation_1_78_1 : checkOrientation 1 (binaryDigits 78) 1 := by
  apply orientation_of_valid 1 78 1 candidate_1_78_1 numeric_1_78_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_78_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_78_1.symm
  · intro _; exact Packed.cap_1_5_78_1.symm

theorem orientation_1_79_0 : checkOrientation 1 (binaryDigits 79) 0 := by
  apply orientation_of_valid 1 79 0 candidate_1_79_0 numeric_1_79_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_79_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_79_0.symm
  · intro _; exact Packed.cap_1_5_79_0.symm

theorem orientation_1_79_1 : checkOrientation 1 (binaryDigits 79) 1 := by
  apply orientation_of_valid 1 79 1 candidate_1_79_1 numeric_1_79_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_79_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_79_1.symm
  · intro _; exact Packed.cap_1_5_79_1.symm
theorem orientation_1_80_0 : checkOrientation 1 (binaryDigits 80) 0 := by
  apply orientation_of_valid 1 80 0 candidate_1_80_0 numeric_1_80_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_80_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_80_0.symm
  · intro _; exact Packed.cap_1_5_80_0.symm

theorem orientation_1_80_1 : checkOrientation 1 (binaryDigits 80) 1 := by
  apply orientation_of_valid 1 80 1 candidate_1_80_1 numeric_1_80_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_80_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_80_1.symm
  · intro _; exact Packed.cap_1_5_80_1.symm

theorem orientation_1_81_0 : checkOrientation 1 (binaryDigits 81) 0 := by
  apply orientation_of_valid 1 81 0 candidate_1_81_0 numeric_1_81_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_81_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_81_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_81_0.symm

theorem orientation_1_81_1 : checkOrientation 1 (binaryDigits 81) 1 := by
  apply orientation_of_valid 1 81 1 candidate_1_81_1 numeric_1_81_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_81_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_81_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_81_1.symm

theorem orientation_1_82_0 : checkOrientation 1 (binaryDigits 82) 0 := by
  apply orientation_of_valid 1 82 0 candidate_1_82_0 numeric_1_82_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_82_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_82_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_82_0.start≤5) h)

theorem orientation_1_82_1 : checkOrientation 1 (binaryDigits 82) 1 := by
  apply orientation_of_valid 1 82 1 candidate_1_82_1 numeric_1_82_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_82_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_82_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_82_1.start≤5) h)

theorem orientation_1_83_0 : checkOrientation 1 (binaryDigits 83) 0 := by
  apply orientation_of_valid 1 83 0 candidate_1_83_0 numeric_1_83_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_83_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_83_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_83_0.symm

theorem orientation_1_83_1 : checkOrientation 1 (binaryDigits 83) 1 := by
  apply orientation_of_valid 1 83 1 candidate_1_83_1 numeric_1_83_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_83_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_83_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_83_1.symm

theorem orientation_1_84_0 : checkOrientation 1 (binaryDigits 84) 0 := by
  apply orientation_of_valid 1 84 0 candidate_1_84_0 numeric_1_84_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_84_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_84_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_84_0.start≤5) h)

theorem orientation_1_84_1 : checkOrientation 1 (binaryDigits 84) 1 := by
  apply orientation_of_valid 1 84 1 candidate_1_84_1 numeric_1_84_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_84_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_84_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_84_1.start≤5) h)

theorem orientation_1_85_0 : checkOrientation 1 (binaryDigits 85) 0 := by
  apply orientation_of_valid 1 85 0 candidate_1_85_0 numeric_1_85_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_85_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_85_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_85_0.start≤5) h)

theorem orientation_1_85_1 : checkOrientation 1 (binaryDigits 85) 1 := by
  apply orientation_of_valid 1 85 1 candidate_1_85_1 numeric_1_85_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_85_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_85_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_85_1.start≤5) h)

theorem orientation_1_86_0 : checkOrientation 1 (binaryDigits 86) 0 := by
  apply orientation_of_valid 1 86 0 candidate_1_86_0 numeric_1_86_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_86_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_86_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_86_0.start≤5) h)

theorem orientation_1_86_1 : checkOrientation 1 (binaryDigits 86) 1 := by
  apply orientation_of_valid 1 86 1 candidate_1_86_1 numeric_1_86_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_86_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_86_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_86_1.start≤5) h)

theorem orientation_1_87_0 : checkOrientation 1 (binaryDigits 87) 0 := by
  apply orientation_of_valid 1 87 0 candidate_1_87_0 numeric_1_87_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_87_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_87_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_87_0.symm

theorem orientation_1_87_1 : checkOrientation 1 (binaryDigits 87) 1 := by
  apply orientation_of_valid 1 87 1 candidate_1_87_1 numeric_1_87_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_87_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_87_1.symm
  · intro _; exact Packed.cap_1_5_87_1.symm

theorem orientation_1_88_0 : checkOrientation 1 (binaryDigits 88) 0 := by
  apply orientation_of_valid 1 88 0 candidate_1_88_0 numeric_1_88_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_88_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_88_0.symm
  · intro _; exact Packed.cap_1_5_88_0.symm

theorem orientation_1_88_1 : checkOrientation 1 (binaryDigits 88) 1 := by
  apply orientation_of_valid 1 88 1 candidate_1_88_1 numeric_1_88_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_88_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_88_1.symm
  · intro _; exact Packed.cap_1_5_88_1.symm

theorem orientation_1_89_0 : checkOrientation 1 (binaryDigits 89) 0 := by
  apply orientation_of_valid 1 89 0 candidate_1_89_0 numeric_1_89_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_89_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_89_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_89_0.symm

theorem orientation_1_89_1 : checkOrientation 1 (binaryDigits 89) 1 := by
  apply orientation_of_valid 1 89 1 candidate_1_89_1 numeric_1_89_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_89_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_89_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_89_1.symm

theorem orientation_1_90_0 : checkOrientation 1 (binaryDigits 90) 0 := by
  apply orientation_of_valid 1 90 0 candidate_1_90_0 numeric_1_90_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_90_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_90_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_90_0.start≤5) h)

theorem orientation_1_90_1 : checkOrientation 1 (binaryDigits 90) 1 := by
  apply orientation_of_valid 1 90 1 candidate_1_90_1 numeric_1_90_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_90_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_90_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_90_1.start≤5) h)

theorem orientation_1_91_0 : checkOrientation 1 (binaryDigits 91) 0 := by
  apply orientation_of_valid 1 91 0 candidate_1_91_0 numeric_1_91_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_91_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_91_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_91_0.symm

theorem orientation_1_91_1 : checkOrientation 1 (binaryDigits 91) 1 := by
  apply orientation_of_valid 1 91 1 candidate_1_91_1 numeric_1_91_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_91_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_91_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_91_1.symm

theorem orientation_1_92_0 : checkOrientation 1 (binaryDigits 92) 0 := by
  apply orientation_of_valid 1 92 0 candidate_1_92_0 numeric_1_92_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_92_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_92_0.symm
  · intro _; exact Packed.cap_1_5_92_0.symm

theorem orientation_1_92_1 : checkOrientation 1 (binaryDigits 92) 1 := by
  apply orientation_of_valid 1 92 1 candidate_1_92_1 numeric_1_92_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_92_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_92_1.symm
  · intro _; exact Packed.cap_1_5_92_1.symm

theorem orientation_1_93_0 : checkOrientation 1 (binaryDigits 93) 0 := by
  apply orientation_of_valid 1 93 0 candidate_1_93_0 numeric_1_93_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_93_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_93_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_93_0.symm

theorem orientation_1_93_1 : checkOrientation 1 (binaryDigits 93) 1 := by
  apply orientation_of_valid 1 93 1 candidate_1_93_1 numeric_1_93_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_93_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_93_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_93_1.symm

theorem orientation_1_94_0 : checkOrientation 1 (binaryDigits 94) 0 := by
  apply orientation_of_valid 1 94 0 candidate_1_94_0 numeric_1_94_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_94_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_94_0.symm
  · intro _; exact Packed.cap_1_5_94_0.symm

theorem orientation_1_94_1 : checkOrientation 1 (binaryDigits 94) 1 := by
  apply orientation_of_valid 1 94 1 candidate_1_94_1 numeric_1_94_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_94_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_94_1.symm
  · intro _; exact Packed.cap_1_5_94_1.symm

theorem orientation_1_95_0 : checkOrientation 1 (binaryDigits 95) 0 := by
  apply orientation_of_valid 1 95 0 candidate_1_95_0 numeric_1_95_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_95_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_95_0.symm
  · intro _; exact Packed.cap_1_5_95_0.symm

theorem orientation_1_95_1 : checkOrientation 1 (binaryDigits 95) 1 := by
  apply orientation_of_valid 1 95 1 candidate_1_95_1 numeric_1_95_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_95_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_95_1.symm
  · intro _; exact Packed.cap_1_5_95_1.symm
theorem orientation_1_96_0 : checkOrientation 1 (binaryDigits 96) 0 := by
  apply orientation_of_valid 1 96 0 candidate_1_96_0 numeric_1_96_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_96_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_96_0.symm
  · intro _; exact Packed.cap_1_5_96_0.symm

theorem orientation_1_96_1 : checkOrientation 1 (binaryDigits 96) 1 := by
  apply orientation_of_valid 1 96 1 candidate_1_96_1 numeric_1_96_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_96_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_96_1.symm
  · intro _; exact Packed.cap_1_5_96_1.symm

theorem orientation_1_97_0 : checkOrientation 1 (binaryDigits 97) 0 := by
  apply orientation_of_valid 1 97 0 candidate_1_97_0 numeric_1_97_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_97_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_97_0.symm
  · intro _; exact Packed.cap_1_5_97_0.symm

theorem orientation_1_97_1 : checkOrientation 1 (binaryDigits 97) 1 := by
  apply orientation_of_valid 1 97 1 candidate_1_97_1 numeric_1_97_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_97_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_97_1.symm
  · intro _; exact Packed.cap_1_5_97_1.symm

theorem orientation_1_98_0 : checkOrientation 1 (binaryDigits 98) 0 := by
  apply orientation_of_valid 1 98 0 candidate_1_98_0 numeric_1_98_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_98_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_98_0.symm
  · intro _; exact Packed.cap_1_5_98_0.symm

theorem orientation_1_98_1 : checkOrientation 1 (binaryDigits 98) 1 := by
  apply orientation_of_valid 1 98 1 candidate_1_98_1 numeric_1_98_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_98_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_98_1.symm
  · intro _; exact Packed.cap_1_5_98_1.symm

theorem orientation_1_99_0 : checkOrientation 1 (binaryDigits 99) 0 := by
  apply orientation_of_valid 1 99 0 candidate_1_99_0 numeric_1_99_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_99_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_99_0.symm
  · intro _; exact Packed.cap_1_5_99_0.symm

theorem orientation_1_99_1 : checkOrientation 1 (binaryDigits 99) 1 := by
  apply orientation_of_valid 1 99 1 candidate_1_99_1 numeric_1_99_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_99_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_99_1.symm
  · intro _; exact Packed.cap_1_5_99_1.symm

theorem orientation_1_100_0 : checkOrientation 1 (binaryDigits 100) 0 := by
  apply orientation_of_valid 1 100 0 candidate_1_100_0 numeric_1_100_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_100_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_100_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_100_0.symm

theorem orientation_1_100_1 : checkOrientation 1 (binaryDigits 100) 1 := by
  apply orientation_of_valid 1 100 1 candidate_1_100_1 numeric_1_100_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_100_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_100_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_100_1.symm

theorem orientation_1_101_0 : checkOrientation 1 (binaryDigits 101) 0 := by
  apply orientation_of_valid 1 101 0 candidate_1_101_0 numeric_1_101_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_101_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_101_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_101_0.symm

theorem orientation_1_101_1 : checkOrientation 1 (binaryDigits 101) 1 := by
  apply orientation_of_valid 1 101 1 candidate_1_101_1 numeric_1_101_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_101_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_101_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_101_1.symm

theorem orientation_1_102_0 : checkOrientation 1 (binaryDigits 102) 0 := by
  apply orientation_of_valid 1 102 0 candidate_1_102_0 numeric_1_102_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_102_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_102_0.symm
  · intro _; exact Packed.cap_1_5_102_0.symm

theorem orientation_1_102_1 : checkOrientation 1 (binaryDigits 102) 1 := by
  apply orientation_of_valid 1 102 1 candidate_1_102_1 numeric_1_102_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_102_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_102_1.symm
  · intro _; exact Packed.cap_1_5_102_1.symm

theorem orientation_1_103_0 : checkOrientation 1 (binaryDigits 103) 0 := by
  apply orientation_of_valid 1 103 0 candidate_1_103_0 numeric_1_103_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_103_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_103_0.symm
  · intro _; exact Packed.cap_1_5_103_0.symm

theorem orientation_1_103_1 : checkOrientation 1 (binaryDigits 103) 1 := by
  apply orientation_of_valid 1 103 1 candidate_1_103_1 numeric_1_103_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_103_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_103_1.symm
  · intro _; exact Packed.cap_1_5_103_1.symm

theorem orientation_1_104_0 : checkOrientation 1 (binaryDigits 104) 0 := by
  apply orientation_of_valid 1 104 0 candidate_1_104_0 numeric_1_104_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_104_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_104_0.symm
  · intro _; exact Packed.cap_1_5_104_0.symm

theorem orientation_1_104_1 : checkOrientation 1 (binaryDigits 104) 1 := by
  apply orientation_of_valid 1 104 1 candidate_1_104_1 numeric_1_104_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_104_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_104_1.symm
  · intro _; exact Packed.cap_1_5_104_1.symm

theorem orientation_1_105_0 : checkOrientation 1 (binaryDigits 105) 0 := by
  apply orientation_of_valid 1 105 0 candidate_1_105_0 numeric_1_105_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_105_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_105_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_105_0.symm

theorem orientation_1_105_1 : checkOrientation 1 (binaryDigits 105) 1 := by
  apply orientation_of_valid 1 105 1 candidate_1_105_1 numeric_1_105_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_105_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_105_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_105_1.symm

theorem orientation_1_106_0 : checkOrientation 1 (binaryDigits 106) 0 := by
  apply orientation_of_valid 1 106 0 candidate_1_106_0 numeric_1_106_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_106_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_106_0.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_106_0.start≤5) h)

theorem orientation_1_106_1 : checkOrientation 1 (binaryDigits 106) 1 := by
  apply orientation_of_valid 1 106 1 candidate_1_106_1 numeric_1_106_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_106_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_106_1.start≤4) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_106_1.start≤5) h)

theorem orientation_1_107_0 : checkOrientation 1 (binaryDigits 107) 0 := by
  apply orientation_of_valid 1 107 0 candidate_1_107_0 numeric_1_107_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_107_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_107_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_107_0.symm

theorem orientation_1_107_1 : checkOrientation 1 (binaryDigits 107) 1 := by
  apply orientation_of_valid 1 107 1 candidate_1_107_1 numeric_1_107_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_107_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_107_1.symm
  · intro _; exact Packed.cap_1_5_107_1.symm

theorem orientation_1_108_0 : checkOrientation 1 (binaryDigits 108) 0 := by
  apply orientation_of_valid 1 108 0 candidate_1_108_0 numeric_1_108_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_108_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_108_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_108_0.symm

theorem orientation_1_108_1 : checkOrientation 1 (binaryDigits 108) 1 := by
  apply orientation_of_valid 1 108 1 candidate_1_108_1 numeric_1_108_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_108_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_108_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_108_1.symm

theorem orientation_1_109_0 : checkOrientation 1 (binaryDigits 109) 0 := by
  apply orientation_of_valid 1 109 0 candidate_1_109_0 numeric_1_109_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_109_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_109_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_109_0.symm

theorem orientation_1_109_1 : checkOrientation 1 (binaryDigits 109) 1 := by
  apply orientation_of_valid 1 109 1 candidate_1_109_1 numeric_1_109_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_109_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_109_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_109_1.symm

theorem orientation_1_110_0 : checkOrientation 1 (binaryDigits 110) 0 := by
  apply orientation_of_valid 1 110 0 candidate_1_110_0 numeric_1_110_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_110_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_110_0.symm
  · intro _; exact Packed.cap_1_5_110_0.symm

theorem orientation_1_110_1 : checkOrientation 1 (binaryDigits 110) 1 := by
  apply orientation_of_valid 1 110 1 candidate_1_110_1 numeric_1_110_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_110_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_110_1.symm
  · intro _; exact Packed.cap_1_5_110_1.symm

theorem orientation_1_111_0 : checkOrientation 1 (binaryDigits 111) 0 := by
  apply orientation_of_valid 1 111 0 candidate_1_111_0 numeric_1_111_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_111_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_111_0.symm
  · intro _; exact Packed.cap_1_5_111_0.symm

theorem orientation_1_111_1 : checkOrientation 1 (binaryDigits 111) 1 := by
  apply orientation_of_valid 1 111 1 candidate_1_111_1 numeric_1_111_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_111_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_111_1.symm
  · intro _; exact Packed.cap_1_5_111_1.symm
theorem orientation_1_112_0 : checkOrientation 1 (binaryDigits 112) 0 := by
  apply orientation_of_valid 1 112 0 candidate_1_112_0 numeric_1_112_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_112_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_112_0.symm
  · intro _; exact Packed.cap_1_5_112_0.symm

theorem orientation_1_112_1 : checkOrientation 1 (binaryDigits 112) 1 := by
  apply orientation_of_valid 1 112 1 candidate_1_112_1 numeric_1_112_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_112_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_112_1.symm
  · intro _; exact Packed.cap_1_5_112_1.symm

theorem orientation_1_113_0 : checkOrientation 1 (binaryDigits 113) 0 := by
  apply orientation_of_valid 1 113 0 candidate_1_113_0 numeric_1_113_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_113_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_113_0.symm
  · intro _; exact Packed.cap_1_5_113_0.symm

theorem orientation_1_113_1 : checkOrientation 1 (binaryDigits 113) 1 := by
  apply orientation_of_valid 1 113 1 candidate_1_113_1 numeric_1_113_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_113_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_113_1.symm
  · intro _; exact Packed.cap_1_5_113_1.symm

theorem orientation_1_114_0 : checkOrientation 1 (binaryDigits 114) 0 := by
  apply orientation_of_valid 1 114 0 candidate_1_114_0 numeric_1_114_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_114_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_114_0.symm
  · intro _; exact Packed.cap_1_5_114_0.symm

theorem orientation_1_114_1 : checkOrientation 1 (binaryDigits 114) 1 := by
  apply orientation_of_valid 1 114 1 candidate_1_114_1 numeric_1_114_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_114_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_114_1.symm
  · intro _; exact Packed.cap_1_5_114_1.symm

theorem orientation_1_115_0 : checkOrientation 1 (binaryDigits 115) 0 := by
  apply orientation_of_valid 1 115 0 candidate_1_115_0 numeric_1_115_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_115_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_115_0.symm
  · intro _; exact Packed.cap_1_5_115_0.symm

theorem orientation_1_115_1 : checkOrientation 1 (binaryDigits 115) 1 := by
  apply orientation_of_valid 1 115 1 candidate_1_115_1 numeric_1_115_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_115_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_115_1.symm
  · intro _; exact Packed.cap_1_5_115_1.symm

theorem orientation_1_116_0 : checkOrientation 1 (binaryDigits 116) 0 := by
  apply orientation_of_valid 1 116 0 candidate_1_116_0 numeric_1_116_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_116_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_116_0.symm
  · intro _; exact Packed.cap_1_5_116_0.symm

theorem orientation_1_116_1 : checkOrientation 1 (binaryDigits 116) 1 := by
  apply orientation_of_valid 1 116 1 candidate_1_116_1 numeric_1_116_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_116_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_116_1.symm
  · intro _; exact Packed.cap_1_5_116_1.symm

theorem orientation_1_117_0 : checkOrientation 1 (binaryDigits 117) 0 := by
  apply orientation_of_valid 1 117 0 candidate_1_117_0 numeric_1_117_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_117_0.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_117_0.start≤4) h)
  · intro _; exact Packed.cap_1_5_117_0.symm

theorem orientation_1_117_1 : checkOrientation 1 (binaryDigits 117) 1 := by
  apply orientation_of_valid 1 117 1 candidate_1_117_1 numeric_1_117_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_117_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_117_1.symm
  · intro _; exact Packed.cap_1_5_117_1.symm

theorem orientation_1_118_0 : checkOrientation 1 (binaryDigits 118) 0 := by
  apply orientation_of_valid 1 118 0 candidate_1_118_0 numeric_1_118_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_118_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_118_0.symm
  · intro _; exact Packed.cap_1_5_118_0.symm

theorem orientation_1_118_1 : checkOrientation 1 (binaryDigits 118) 1 := by
  apply orientation_of_valid 1 118 1 candidate_1_118_1 numeric_1_118_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_118_1.start≤3) h)
  · exact fun h => False.elim ((by decide : ¬candidate_1_118_1.start≤4) h)
  · intro _; exact Packed.cap_1_5_118_1.symm

theorem orientation_1_119_0 : checkOrientation 1 (binaryDigits 119) 0 := by
  apply orientation_of_valid 1 119 0 candidate_1_119_0 numeric_1_119_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_119_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_119_0.symm
  · intro _; exact Packed.cap_1_5_119_0.symm

theorem orientation_1_119_1 : checkOrientation 1 (binaryDigits 119) 1 := by
  apply orientation_of_valid 1 119 1 candidate_1_119_1 numeric_1_119_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_119_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_119_1.symm
  · intro _; exact Packed.cap_1_5_119_1.symm

theorem orientation_1_120_0 : checkOrientation 1 (binaryDigits 120) 0 := by
  apply orientation_of_valid 1 120 0 candidate_1_120_0 numeric_1_120_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_120_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_120_0.symm
  · intro _; exact Packed.cap_1_5_120_0.symm

theorem orientation_1_120_1 : checkOrientation 1 (binaryDigits 120) 1 := by
  apply orientation_of_valid 1 120 1 candidate_1_120_1 numeric_1_120_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_120_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_120_1.symm
  · intro _; exact Packed.cap_1_5_120_1.symm

theorem orientation_1_121_0 : checkOrientation 1 (binaryDigits 121) 0 := by
  apply orientation_of_valid 1 121 0 candidate_1_121_0 numeric_1_121_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_121_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_121_0.symm
  · intro _; exact Packed.cap_1_5_121_0.symm

theorem orientation_1_121_1 : checkOrientation 1 (binaryDigits 121) 1 := by
  apply orientation_of_valid 1 121 1 candidate_1_121_1 numeric_1_121_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_121_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_121_1.symm
  · intro _; exact Packed.cap_1_5_121_1.symm

theorem orientation_1_122_0 : checkOrientation 1 (binaryDigits 122) 0 := by
  apply orientation_of_valid 1 122 0 candidate_1_122_0 numeric_1_122_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_122_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_122_0.symm
  · intro _; exact Packed.cap_1_5_122_0.symm

theorem orientation_1_122_1 : checkOrientation 1 (binaryDigits 122) 1 := by
  apply orientation_of_valid 1 122 1 candidate_1_122_1 numeric_1_122_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_122_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_122_1.symm
  · intro _; exact Packed.cap_1_5_122_1.symm

theorem orientation_1_123_0 : checkOrientation 1 (binaryDigits 123) 0 := by
  apply orientation_of_valid 1 123 0 candidate_1_123_0 numeric_1_123_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_123_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_123_0.symm
  · intro _; exact Packed.cap_1_5_123_0.symm

theorem orientation_1_123_1 : checkOrientation 1 (binaryDigits 123) 1 := by
  apply orientation_of_valid 1 123 1 candidate_1_123_1 numeric_1_123_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_123_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_123_1.symm
  · intro _; exact Packed.cap_1_5_123_1.symm

theorem orientation_1_124_0 : checkOrientation 1 (binaryDigits 124) 0 := by
  apply orientation_of_valid 1 124 0 candidate_1_124_0 numeric_1_124_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_124_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_124_0.symm
  · intro _; exact Packed.cap_1_5_124_0.symm

theorem orientation_1_124_1 : checkOrientation 1 (binaryDigits 124) 1 := by
  apply orientation_of_valid 1 124 1 candidate_1_124_1 numeric_1_124_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_124_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_124_1.symm
  · intro _; exact Packed.cap_1_5_124_1.symm

theorem orientation_1_125_0 : checkOrientation 1 (binaryDigits 125) 0 := by
  apply orientation_of_valid 1 125 0 candidate_1_125_0 numeric_1_125_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_125_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_125_0.symm
  · intro _; exact Packed.cap_1_5_125_0.symm

theorem orientation_1_125_1 : checkOrientation 1 (binaryDigits 125) 1 := by
  apply orientation_of_valid 1 125 1 candidate_1_125_1 numeric_1_125_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_125_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_125_1.symm
  · intro _; exact Packed.cap_1_5_125_1.symm

theorem orientation_1_126_0 : checkOrientation 1 (binaryDigits 126) 0 := by
  apply orientation_of_valid 1 126 0 candidate_1_126_0 numeric_1_126_0
  · exact fun h => False.elim ((by decide : ¬candidate_1_126_0.start≤3) h)
  · intro _; exact Packed.cap_1_4_126_0.symm
  · intro _; exact Packed.cap_1_5_126_0.symm

theorem orientation_1_126_1 : checkOrientation 1 (binaryDigits 126) 1 := by
  apply orientation_of_valid 1 126 1 candidate_1_126_1 numeric_1_126_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_126_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_126_1.symm
  · intro _; exact Packed.cap_1_5_126_1.symm

theorem orientation_1_127_0 : checkOrientation 1 (binaryDigits 127) 0 := by
  apply orientation_of_valid 1 127 0 candidate_1_127_0 numeric_1_127_0
  · intro _; exact Packed.cap_1_3_127_0.symm
  · intro _; exact Packed.cap_1_4_127_0.symm
  · intro _; exact Packed.cap_1_5_127_0.symm

theorem orientation_1_127_1 : checkOrientation 1 (binaryDigits 127) 1 := by
  apply orientation_of_valid 1 127 1 candidate_1_127_1 numeric_1_127_1
  · exact fun h => False.elim ((by decide : ¬candidate_1_127_1.start≤3) h)
  · intro _; exact Packed.cap_1_4_127_1.symm
  · intro _; exact Packed.cap_1_5_127_1.symm

theorem sectors_1 : sectors 1 := by
  apply sectors_of_orientations
  intro p z
  fin_cases p <;> fin_cases z
  · exact orientation_1_0_0
  · exact orientation_1_0_1
  · exact orientation_1_1_0
  · exact orientation_1_1_1
  · exact orientation_1_2_0
  · exact orientation_1_2_1
  · exact orientation_1_3_0
  · exact orientation_1_3_1
  · exact orientation_1_4_0
  · exact orientation_1_4_1
  · exact orientation_1_5_0
  · exact orientation_1_5_1
  · exact orientation_1_6_0
  · exact orientation_1_6_1
  · exact orientation_1_7_0
  · exact orientation_1_7_1
  · exact orientation_1_8_0
  · exact orientation_1_8_1
  · exact orientation_1_9_0
  · exact orientation_1_9_1
  · exact orientation_1_10_0
  · exact orientation_1_10_1
  · exact orientation_1_11_0
  · exact orientation_1_11_1
  · exact orientation_1_12_0
  · exact orientation_1_12_1
  · exact orientation_1_13_0
  · exact orientation_1_13_1
  · exact orientation_1_14_0
  · exact orientation_1_14_1
  · exact orientation_1_15_0
  · exact orientation_1_15_1
  · exact orientation_1_16_0
  · exact orientation_1_16_1
  · exact orientation_1_17_0
  · exact orientation_1_17_1
  · exact orientation_1_18_0
  · exact orientation_1_18_1
  · exact orientation_1_19_0
  · exact orientation_1_19_1
  · exact orientation_1_20_0
  · exact orientation_1_20_1
  · exact orientation_1_21_0
  · exact orientation_1_21_1
  · exact orientation_1_22_0
  · exact orientation_1_22_1
  · exact orientation_1_23_0
  · exact orientation_1_23_1
  · exact orientation_1_24_0
  · exact orientation_1_24_1
  · exact orientation_1_25_0
  · exact orientation_1_25_1
  · exact orientation_1_26_0
  · exact orientation_1_26_1
  · exact orientation_1_27_0
  · exact orientation_1_27_1
  · exact orientation_1_28_0
  · exact orientation_1_28_1
  · exact orientation_1_29_0
  · exact orientation_1_29_1
  · exact orientation_1_30_0
  · exact orientation_1_30_1
  · exact orientation_1_31_0
  · exact orientation_1_31_1
  · exact orientation_1_32_0
  · exact orientation_1_32_1
  · exact orientation_1_33_0
  · exact orientation_1_33_1
  · exact orientation_1_34_0
  · exact orientation_1_34_1
  · exact orientation_1_35_0
  · exact orientation_1_35_1
  · exact orientation_1_36_0
  · exact orientation_1_36_1
  · exact orientation_1_37_0
  · exact orientation_1_37_1
  · exact orientation_1_38_0
  · exact orientation_1_38_1
  · exact orientation_1_39_0
  · exact orientation_1_39_1
  · exact orientation_1_40_0
  · exact orientation_1_40_1
  · exact orientation_1_41_0
  · exact orientation_1_41_1
  · exact orientation_1_42_0
  · exact orientation_1_42_1
  · exact orientation_1_43_0
  · exact orientation_1_43_1
  · exact orientation_1_44_0
  · exact orientation_1_44_1
  · exact orientation_1_45_0
  · exact orientation_1_45_1
  · exact orientation_1_46_0
  · exact orientation_1_46_1
  · exact orientation_1_47_0
  · exact orientation_1_47_1
  · exact orientation_1_48_0
  · exact orientation_1_48_1
  · exact orientation_1_49_0
  · exact orientation_1_49_1
  · exact orientation_1_50_0
  · exact orientation_1_50_1
  · exact orientation_1_51_0
  · exact orientation_1_51_1
  · exact orientation_1_52_0
  · exact orientation_1_52_1
  · exact orientation_1_53_0
  · exact orientation_1_53_1
  · exact orientation_1_54_0
  · exact orientation_1_54_1
  · exact orientation_1_55_0
  · exact orientation_1_55_1
  · exact orientation_1_56_0
  · exact orientation_1_56_1
  · exact orientation_1_57_0
  · exact orientation_1_57_1
  · exact orientation_1_58_0
  · exact orientation_1_58_1
  · exact orientation_1_59_0
  · exact orientation_1_59_1
  · exact orientation_1_60_0
  · exact orientation_1_60_1
  · exact orientation_1_61_0
  · exact orientation_1_61_1
  · exact orientation_1_62_0
  · exact orientation_1_62_1
  · exact orientation_1_63_0
  · exact orientation_1_63_1
  · exact orientation_1_64_0
  · exact orientation_1_64_1
  · exact orientation_1_65_0
  · exact orientation_1_65_1
  · exact orientation_1_66_0
  · exact orientation_1_66_1
  · exact orientation_1_67_0
  · exact orientation_1_67_1
  · exact orientation_1_68_0
  · exact orientation_1_68_1
  · exact orientation_1_69_0
  · exact orientation_1_69_1
  · exact orientation_1_70_0
  · exact orientation_1_70_1
  · exact orientation_1_71_0
  · exact orientation_1_71_1
  · exact orientation_1_72_0
  · exact orientation_1_72_1
  · exact orientation_1_73_0
  · exact orientation_1_73_1
  · exact orientation_1_74_0
  · exact orientation_1_74_1
  · exact orientation_1_75_0
  · exact orientation_1_75_1
  · exact orientation_1_76_0
  · exact orientation_1_76_1
  · exact orientation_1_77_0
  · exact orientation_1_77_1
  · exact orientation_1_78_0
  · exact orientation_1_78_1
  · exact orientation_1_79_0
  · exact orientation_1_79_1
  · exact orientation_1_80_0
  · exact orientation_1_80_1
  · exact orientation_1_81_0
  · exact orientation_1_81_1
  · exact orientation_1_82_0
  · exact orientation_1_82_1
  · exact orientation_1_83_0
  · exact orientation_1_83_1
  · exact orientation_1_84_0
  · exact orientation_1_84_1
  · exact orientation_1_85_0
  · exact orientation_1_85_1
  · exact orientation_1_86_0
  · exact orientation_1_86_1
  · exact orientation_1_87_0
  · exact orientation_1_87_1
  · exact orientation_1_88_0
  · exact orientation_1_88_1
  · exact orientation_1_89_0
  · exact orientation_1_89_1
  · exact orientation_1_90_0
  · exact orientation_1_90_1
  · exact orientation_1_91_0
  · exact orientation_1_91_1
  · exact orientation_1_92_0
  · exact orientation_1_92_1
  · exact orientation_1_93_0
  · exact orientation_1_93_1
  · exact orientation_1_94_0
  · exact orientation_1_94_1
  · exact orientation_1_95_0
  · exact orientation_1_95_1
  · exact orientation_1_96_0
  · exact orientation_1_96_1
  · exact orientation_1_97_0
  · exact orientation_1_97_1
  · exact orientation_1_98_0
  · exact orientation_1_98_1
  · exact orientation_1_99_0
  · exact orientation_1_99_1
  · exact orientation_1_100_0
  · exact orientation_1_100_1
  · exact orientation_1_101_0
  · exact orientation_1_101_1
  · exact orientation_1_102_0
  · exact orientation_1_102_1
  · exact orientation_1_103_0
  · exact orientation_1_103_1
  · exact orientation_1_104_0
  · exact orientation_1_104_1
  · exact orientation_1_105_0
  · exact orientation_1_105_1
  · exact orientation_1_106_0
  · exact orientation_1_106_1
  · exact orientation_1_107_0
  · exact orientation_1_107_1
  · exact orientation_1_108_0
  · exact orientation_1_108_1
  · exact orientation_1_109_0
  · exact orientation_1_109_1
  · exact orientation_1_110_0
  · exact orientation_1_110_1
  · exact orientation_1_111_0
  · exact orientation_1_111_1
  · exact orientation_1_112_0
  · exact orientation_1_112_1
  · exact orientation_1_113_0
  · exact orientation_1_113_1
  · exact orientation_1_114_0
  · exact orientation_1_114_1
  · exact orientation_1_115_0
  · exact orientation_1_115_1
  · exact orientation_1_116_0
  · exact orientation_1_116_1
  · exact orientation_1_117_0
  · exact orientation_1_117_1
  · exact orientation_1_118_0
  · exact orientation_1_118_1
  · exact orientation_1_119_0
  · exact orientation_1_119_1
  · exact orientation_1_120_0
  · exact orientation_1_120_1
  · exact orientation_1_121_0
  · exact orientation_1_121_1
  · exact orientation_1_122_0
  · exact orientation_1_122_1
  · exact orientation_1_123_0
  · exact orientation_1_123_1
  · exact orientation_1_124_0
  · exact orientation_1_124_1
  · exact orientation_1_125_0
  · exact orientation_1_125_1
  · exact orientation_1_126_0
  · exact orientation_1_126_1
  · exact orientation_1_127_0
  · exact orientation_1_127_1

theorem local_1 (h : ℤ) (x : Shape) (m : ℕ) (hh : 0≤h) (hm : 14≤m) :
    0≤localMargin 1 h (shapeList x) m := local_of_sectors 1 capChecks1 sectors_1 h x m hh hm

end WangEight.Odd.Middle
