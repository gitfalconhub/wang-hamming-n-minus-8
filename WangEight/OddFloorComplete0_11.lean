import WangEight.OddFloorLanes
import WangEight.OddSharedCaps0_1
import WangEight.OddFloorData0_11

namespace WangEight.Odd.FloorCheck
open Middle

theorem cell_0_11_0_0_holds : orientation 0 11 0 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_0_0_test
  · intro _; exact Packed.cap_0_3_0_0 |>.symm
  · intro _; exact Packed.cap_0_4_0_0 |>.symm
  · intro _; exact Packed.cap_0_5_0_0 |>.symm
theorem cell_0_11_0_1_holds : orientation 0 11 0 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_0_1_test
  · intro _; exact Packed.cap_0_3_0_1 |>.symm
  · intro _; exact Packed.cap_0_4_0_1 |>.symm
  · intro _; exact Packed.cap_0_5_0_1 |>.symm
theorem cell_0_11_1_0_holds : orientation 0 11 1 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_1_0_test
  · intro _; exact Packed.cap_0_3_1_0 |>.symm
  · intro _; exact Packed.cap_0_4_1_0 |>.symm
  · intro _; exact Packed.cap_0_5_1_0 |>.symm
theorem cell_0_11_1_1_holds : orientation 0 11 1 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_1_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_1_1 |>.symm
  · intro _; exact Packed.cap_0_5_1_1 |>.symm
theorem cell_0_11_2_0_holds : orientation 0 11 2 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_2_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_2_0 |>.symm
  · intro _; exact Packed.cap_0_5_2_0 |>.symm
theorem cell_0_11_2_1_holds : orientation 0 11 2 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_2_1_test
  · intro _; exact Packed.cap_0_3_2_1 |>.symm
  · intro _; exact Packed.cap_0_4_2_1 |>.symm
  · intro _; exact Packed.cap_0_5_2_1 |>.symm
theorem cell_0_11_3_0_holds : orientation 0 11 3 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_3_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_3_0 |>.symm
  · intro _; exact Packed.cap_0_5_3_0 |>.symm
theorem cell_0_11_3_1_holds : orientation 0 11 3 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_3_1_test
  · intro _; exact Packed.cap_0_3_3_1 |>.symm
  · intro _; exact Packed.cap_0_4_3_1 |>.symm
  · intro _; exact Packed.cap_0_5_3_1 |>.symm
theorem cell_0_11_4_0_holds : orientation 0 11 4 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_4_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_4_0 |>.symm
  · intro _; exact Packed.cap_0_5_4_0 |>.symm
theorem cell_0_11_4_1_holds : orientation 0 11 4 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_4_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_4_1 |>.symm
  · intro _; exact Packed.cap_0_5_4_1 |>.symm
theorem cell_0_11_5_0_holds : orientation 0 11 5 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_5_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_5_0 |>.symm
  · intro _; exact Packed.cap_0_5_5_0 |>.symm
theorem cell_0_11_5_1_holds : orientation 0 11 5 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_5_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_5_1 |>.symm
  · intro _; exact Packed.cap_0_5_5_1 |>.symm
theorem cell_0_11_6_0_holds : orientation 0 11 6 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_6_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_6_0 |>.symm
  · intro _; exact Packed.cap_0_5_6_0 |>.symm
theorem cell_0_11_6_1_holds : orientation 0 11 6 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_6_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_6_1 |>.symm
  · intro _; exact Packed.cap_0_5_6_1 |>.symm
theorem cell_0_11_7_0_holds : orientation 0 11 7 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_7_0_test
  · intro _; exact Packed.cap_0_3_7_0 |>.symm
  · intro _; exact Packed.cap_0_4_7_0 |>.symm
  · intro _; exact Packed.cap_0_5_7_0 |>.symm
theorem cell_0_11_7_1_holds : orientation 0 11 7 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_7_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_7_1 |>.symm
  · intro _; exact Packed.cap_0_5_7_1 |>.symm
theorem cell_0_11_8_0_holds : orientation 0 11 8 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_8_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_8_0 |>.symm
  · intro _; exact Packed.cap_0_5_8_0 |>.symm
theorem cell_0_11_8_1_holds : orientation 0 11 8 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_8_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_8_1 |>.symm
  · intro _; exact Packed.cap_0_5_8_1 |>.symm
theorem cell_0_11_9_0_holds : orientation 0 11 9 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_9_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_9_0 |>.symm
  · intro _; exact Packed.cap_0_5_9_0 |>.symm
theorem cell_0_11_9_1_holds : orientation 0 11 9 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_9_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_9_1 |>.symm
  · intro _; exact Packed.cap_0_5_9_1 |>.symm
theorem cell_0_11_10_0_holds : orientation 0 11 10 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_10_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_10_0 |>.symm
  · intro _; exact Packed.cap_0_5_10_0 |>.symm
theorem cell_0_11_10_1_holds : orientation 0 11 10 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_10_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_10_1 |>.symm
  · intro _; exact Packed.cap_0_5_10_1 |>.symm
theorem cell_0_11_11_0_holds : orientation 0 11 11 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_11_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_11_0 |>.symm
  · intro _; exact Packed.cap_0_5_11_0 |>.symm
theorem cell_0_11_11_1_holds : orientation 0 11 11 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_11_1_test
  · intro _; exact Packed.cap_0_3_11_1 |>.symm
  · intro _; exact Packed.cap_0_4_11_1 |>.symm
  · intro _; exact Packed.cap_0_5_11_1 |>.symm
theorem cell_0_11_12_0_holds : orientation 0 11 12 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_12_0_test
  · intro _; exact Packed.cap_0_3_12_0 |>.symm
  · intro _; exact Packed.cap_0_4_12_0 |>.symm
  · intro _; exact Packed.cap_0_5_12_0 |>.symm
theorem cell_0_11_12_1_holds : orientation 0 11 12 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_12_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_12_1 |>.symm
  · intro _; exact Packed.cap_0_5_12_1 |>.symm
theorem cell_0_11_13_0_holds : orientation 0 11 13 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_13_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_13_0 |>.symm
  · intro _; exact Packed.cap_0_5_13_0 |>.symm
theorem cell_0_11_13_1_holds : orientation 0 11 13 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_13_1_test
  · intro _; exact Packed.cap_0_3_13_1 |>.symm
  · intro _; exact Packed.cap_0_4_13_1 |>.symm
  · intro _; exact Packed.cap_0_5_13_1 |>.symm
theorem cell_0_11_14_0_holds : orientation 0 11 14 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_14_0_test
  · intro _; exact Packed.cap_0_3_14_0 |>.symm
  · intro _; exact Packed.cap_0_4_14_0 |>.symm
  · intro _; exact Packed.cap_0_5_14_0 |>.symm
theorem cell_0_11_14_1_holds : orientation 0 11 14 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_14_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_14_1 |>.symm
  · intro _; exact Packed.cap_0_5_14_1 |>.symm
theorem cell_0_11_15_0_holds : orientation 0 11 15 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_15_0_test
  · intro _; exact Packed.cap_0_3_15_0 |>.symm
  · intro _; exact Packed.cap_0_4_15_0 |>.symm
  · intro _; exact Packed.cap_0_5_15_0 |>.symm
theorem cell_0_11_15_1_holds : orientation 0 11 15 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_15_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_15_1 |>.symm
  · intro _; exact Packed.cap_0_5_15_1 |>.symm

theorem cell_0_11_16_0_holds : orientation 0 11 16 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_16_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_16_0 |>.symm
  · intro _; exact Packed.cap_0_5_16_0 |>.symm
theorem cell_0_11_16_1_holds : orientation 0 11 16 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_16_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_16_1 |>.symm
  · intro _; exact Packed.cap_0_5_16_1 |>.symm
theorem cell_0_11_17_0_holds : orientation 0 11 17 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_17_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_17_0 |>.symm
  · intro _; exact Packed.cap_0_5_17_0 |>.symm
theorem cell_0_11_17_1_holds : orientation 0 11 17 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_17_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_17_1 |>.symm
  · intro _; exact Packed.cap_0_5_17_1 |>.symm
theorem cell_0_11_18_0_holds : orientation 0 11 18 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_18_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_18_0 |>.symm
  · intro _; exact Packed.cap_0_5_18_0 |>.symm
theorem cell_0_11_18_1_holds : orientation 0 11 18 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_18_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_18_1 |>.symm
  · intro _; exact Packed.cap_0_5_18_1 |>.symm
theorem cell_0_11_19_0_holds : orientation 0 11 19 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_19_0_test
  · intro _; exact Packed.cap_0_3_19_0 |>.symm
  · intro _; exact Packed.cap_0_4_19_0 |>.symm
  · intro _; exact Packed.cap_0_5_19_0 |>.symm
theorem cell_0_11_19_1_holds : orientation 0 11 19 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_19_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_19_1 |>.symm
  · intro _; exact Packed.cap_0_5_19_1 |>.symm
theorem cell_0_11_20_0_holds : orientation 0 11 20 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_20_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_20_0 |>.symm
  · intro _; exact Packed.cap_0_5_20_0 |>.symm
theorem cell_0_11_20_1_holds : orientation 0 11 20 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_20_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_20_1 |>.symm
  · intro _; exact Packed.cap_0_5_20_1 |>.symm
theorem cell_0_11_21_0_holds : orientation 0 11 21 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_21_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_21_0 |>.symm
theorem cell_0_11_21_1_holds : orientation 0 11 21 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_21_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_21_1 |>.symm
theorem cell_0_11_22_0_holds : orientation 0 11 22 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_22_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_22_0 |>.symm
  · intro _; exact Packed.cap_0_5_22_0 |>.symm
theorem cell_0_11_22_1_holds : orientation 0 11 22 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_22_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_22_1 |>.symm
  · intro _; exact Packed.cap_0_5_22_1 |>.symm
theorem cell_0_11_23_0_holds : orientation 0 11 23 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_23_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_23_0 |>.symm
  · intro _; exact Packed.cap_0_5_23_0 |>.symm
theorem cell_0_11_23_1_holds : orientation 0 11 23 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_23_1_test
  · intro _; exact Packed.cap_0_3_23_1 |>.symm
  · intro _; exact Packed.cap_0_4_23_1 |>.symm
  · intro _; exact Packed.cap_0_5_23_1 |>.symm
theorem cell_0_11_24_0_holds : orientation 0 11 24 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_24_0_test
  · intro _; exact Packed.cap_0_3_24_0 |>.symm
  · intro _; exact Packed.cap_0_4_24_0 |>.symm
  · intro _; exact Packed.cap_0_5_24_0 |>.symm
theorem cell_0_11_24_1_holds : orientation 0 11 24 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_24_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_24_1 |>.symm
  · intro _; exact Packed.cap_0_5_24_1 |>.symm
theorem cell_0_11_25_0_holds : orientation 0 11 25 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_25_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_25_0 |>.symm
  · intro _; exact Packed.cap_0_5_25_0 |>.symm
theorem cell_0_11_25_1_holds : orientation 0 11 25 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_25_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_25_1 |>.symm
  · intro _; exact Packed.cap_0_5_25_1 |>.symm
theorem cell_0_11_26_0_holds : orientation 0 11 26 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_26_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_26_0 |>.symm
  · intro _; exact Packed.cap_0_5_26_0 |>.symm
theorem cell_0_11_26_1_holds : orientation 0 11 26 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_26_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_26_1 |>.symm
  · intro _; exact Packed.cap_0_5_26_1 |>.symm
theorem cell_0_11_27_0_holds : orientation 0 11 27 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_27_0_test
  · intro _; exact Packed.cap_0_3_27_0 |>.symm
  · intro _; exact Packed.cap_0_4_27_0 |>.symm
  · intro _; exact Packed.cap_0_5_27_0 |>.symm
theorem cell_0_11_27_1_holds : orientation 0 11 27 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_27_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_27_1 |>.symm
  · intro _; exact Packed.cap_0_5_27_1 |>.symm
theorem cell_0_11_28_0_holds : orientation 0 11 28 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_28_0_test
  · intro _; exact Packed.cap_0_3_28_0 |>.symm
  · intro _; exact Packed.cap_0_4_28_0 |>.symm
  · intro _; exact Packed.cap_0_5_28_0 |>.symm
theorem cell_0_11_28_1_holds : orientation 0 11 28 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_28_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_28_1 |>.symm
  · intro _; exact Packed.cap_0_5_28_1 |>.symm
theorem cell_0_11_29_0_holds : orientation 0 11 29 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_29_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_29_0 |>.symm
  · intro _; exact Packed.cap_0_5_29_0 |>.symm
theorem cell_0_11_29_1_holds : orientation 0 11 29 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_29_1_test
  · intro _; exact Packed.cap_0_3_29_1 |>.symm
  · intro _; exact Packed.cap_0_4_29_1 |>.symm
  · intro _; exact Packed.cap_0_5_29_1 |>.symm
theorem cell_0_11_30_0_holds : orientation 0 11 30 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_30_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_30_0 |>.symm
  · intro _; exact Packed.cap_0_5_30_0 |>.symm
theorem cell_0_11_30_1_holds : orientation 0 11 30 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_30_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_30_1 |>.symm
  · intro _; exact Packed.cap_0_5_30_1 |>.symm
theorem cell_0_11_31_0_holds : orientation 0 11 31 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_31_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_31_0 |>.symm
  · intro _; exact Packed.cap_0_5_31_0 |>.symm
theorem cell_0_11_31_1_holds : orientation 0 11 31 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_31_1_test
  · intro _; exact Packed.cap_0_3_31_1 |>.symm
  · intro _; exact Packed.cap_0_4_31_1 |>.symm
  · intro _; exact Packed.cap_0_5_31_1 |>.symm

theorem cell_0_11_32_0_holds : orientation 0 11 32 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_32_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_32_0 |>.symm
  · intro _; exact Packed.cap_0_5_32_0 |>.symm
theorem cell_0_11_32_1_holds : orientation 0 11 32 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_32_1_test
  · intro _; exact Packed.cap_0_3_32_1 |>.symm
  · intro _; exact Packed.cap_0_4_32_1 |>.symm
  · intro _; exact Packed.cap_0_5_32_1 |>.symm
theorem cell_0_11_33_0_holds : orientation 0 11 33 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_33_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_33_0 |>.symm
  · intro _; exact Packed.cap_0_5_33_0 |>.symm
theorem cell_0_11_33_1_holds : orientation 0 11 33 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_33_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_33_1 |>.symm
  · intro _; exact Packed.cap_0_5_33_1 |>.symm
theorem cell_0_11_34_0_holds : orientation 0 11 34 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_34_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_34_0 |>.symm
  · intro _; exact Packed.cap_0_5_34_0 |>.symm
theorem cell_0_11_34_1_holds : orientation 0 11 34 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_34_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_34_1 |>.symm
  · intro _; exact Packed.cap_0_5_34_1 |>.symm
theorem cell_0_11_35_0_holds : orientation 0 11 35 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_35_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_35_0 |>.symm
  · intro _; exact Packed.cap_0_5_35_0 |>.symm
theorem cell_0_11_35_1_holds : orientation 0 11 35 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_35_1_test
  · intro _; exact Packed.cap_0_3_35_1 |>.symm
  · intro _; exact Packed.cap_0_4_35_1 |>.symm
  · intro _; exact Packed.cap_0_5_35_1 |>.symm
theorem cell_0_11_36_0_holds : orientation 0 11 36 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_36_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_36_0 |>.symm
  · intro _; exact Packed.cap_0_5_36_0 |>.symm
theorem cell_0_11_36_1_holds : orientation 0 11 36 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_36_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_36_1 |>.symm
  · intro _; exact Packed.cap_0_5_36_1 |>.symm
theorem cell_0_11_37_0_holds : orientation 0 11 37 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_37_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_37_0 |>.symm
theorem cell_0_11_37_1_holds : orientation 0 11 37 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_37_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_37_1 |>.symm
  · intro _; exact Packed.cap_0_5_37_1 |>.symm
theorem cell_0_11_38_0_holds : orientation 0 11 38 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_38_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_38_0 |>.symm
  · intro _; exact Packed.cap_0_5_38_0 |>.symm
theorem cell_0_11_38_1_holds : orientation 0 11 38 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_38_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_38_1 |>.symm
  · intro _; exact Packed.cap_0_5_38_1 |>.symm
theorem cell_0_11_39_0_holds : orientation 0 11 39 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_39_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_39_0 |>.symm
  · intro _; exact Packed.cap_0_5_39_0 |>.symm
theorem cell_0_11_39_1_holds : orientation 0 11 39 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_39_1_test
  · intro _; exact Packed.cap_0_3_39_1 |>.symm
  · intro _; exact Packed.cap_0_4_39_1 |>.symm
  · intro _; exact Packed.cap_0_5_39_1 |>.symm
theorem cell_0_11_40_0_holds : orientation 0 11 40 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_40_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_40_0 |>.symm
  · intro _; exact Packed.cap_0_5_40_0 |>.symm
theorem cell_0_11_40_1_holds : orientation 0 11 40 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_40_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_40_1 |>.symm
  · intro _; exact Packed.cap_0_5_40_1 |>.symm
theorem cell_0_11_41_0_holds : orientation 0 11 41 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_41_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_41_0 |>.symm
theorem cell_0_11_41_1_holds : orientation 0 11 41 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_41_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_41_1 |>.symm
  · intro _; exact Packed.cap_0_5_41_1 |>.symm
theorem cell_0_11_42_0_holds : orientation 0 11 42 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_42_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_42_0 |>.symm
theorem cell_0_11_42_1_holds : orientation 0 11 42 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_42_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_42_1 |>.symm
theorem cell_0_11_43_0_holds : orientation 0 11 43 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_43_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_43_0 |>.symm
theorem cell_0_11_43_1_holds : orientation 0 11 43 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_43_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_43_1 |>.symm
theorem cell_0_11_44_0_holds : orientation 0 11 44 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_44_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_44_0 |>.symm
  · intro _; exact Packed.cap_0_5_44_0 |>.symm
theorem cell_0_11_44_1_holds : orientation 0 11 44 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_44_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_44_1 |>.symm
  · intro _; exact Packed.cap_0_5_44_1 |>.symm
theorem cell_0_11_45_0_holds : orientation 0 11 45 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_45_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_45_0 |>.symm
theorem cell_0_11_45_1_holds : orientation 0 11 45 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_45_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_45_1 |>.symm
  · intro _; exact Packed.cap_0_5_45_1 |>.symm
theorem cell_0_11_46_0_holds : orientation 0 11 46 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_46_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_46_0 |>.symm
  · intro _; exact Packed.cap_0_5_46_0 |>.symm
theorem cell_0_11_46_1_holds : orientation 0 11 46 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_46_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_46_1 |>.symm
  · intro _; exact Packed.cap_0_5_46_1 |>.symm
theorem cell_0_11_47_0_holds : orientation 0 11 47 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_47_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_47_0 |>.symm
  · intro _; exact Packed.cap_0_5_47_0 |>.symm
theorem cell_0_11_47_1_holds : orientation 0 11 47 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_47_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_47_1 |>.symm
  · intro _; exact Packed.cap_0_5_47_1 |>.symm

theorem cell_0_11_48_0_holds : orientation 0 11 48 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_48_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_48_0 |>.symm
  · intro _; exact Packed.cap_0_5_48_0 |>.symm
theorem cell_0_11_48_1_holds : orientation 0 11 48 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_48_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_48_1 |>.symm
  · intro _; exact Packed.cap_0_5_48_1 |>.symm
theorem cell_0_11_49_0_holds : orientation 0 11 49 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_49_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_49_0 |>.symm
  · intro _; exact Packed.cap_0_5_49_0 |>.symm
theorem cell_0_11_49_1_holds : orientation 0 11 49 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_49_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_49_1 |>.symm
  · intro _; exact Packed.cap_0_5_49_1 |>.symm
theorem cell_0_11_50_0_holds : orientation 0 11 50 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_50_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_50_0 |>.symm
  · intro _; exact Packed.cap_0_5_50_0 |>.symm
theorem cell_0_11_50_1_holds : orientation 0 11 50 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_50_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_50_1 |>.symm
  · intro _; exact Packed.cap_0_5_50_1 |>.symm
theorem cell_0_11_51_0_holds : orientation 0 11 51 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_51_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_51_0 |>.symm
  · intro _; exact Packed.cap_0_5_51_0 |>.symm
theorem cell_0_11_51_1_holds : orientation 0 11 51 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_51_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_51_1 |>.symm
  · intro _; exact Packed.cap_0_5_51_1 |>.symm
theorem cell_0_11_52_0_holds : orientation 0 11 52 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_52_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_52_0 |>.symm
  · intro _; exact Packed.cap_0_5_52_0 |>.symm
theorem cell_0_11_52_1_holds : orientation 0 11 52 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_52_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_52_1 |>.symm
  · intro _; exact Packed.cap_0_5_52_1 |>.symm
theorem cell_0_11_53_0_holds : orientation 0 11 53 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_53_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_53_0 |>.symm
theorem cell_0_11_53_1_holds : orientation 0 11 53 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_53_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_53_1 |>.symm
  · intro _; exact Packed.cap_0_5_53_1 |>.symm
theorem cell_0_11_54_0_holds : orientation 0 11 54 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_54_0_test
  · intro _; exact Packed.cap_0_3_54_0 |>.symm
  · intro _; exact Packed.cap_0_4_54_0 |>.symm
  · intro _; exact Packed.cap_0_5_54_0 |>.symm
theorem cell_0_11_54_1_holds : orientation 0 11 54 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_54_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_54_1 |>.symm
  · intro _; exact Packed.cap_0_5_54_1 |>.symm
theorem cell_0_11_55_0_holds : orientation 0 11 55 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_55_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_55_0 |>.symm
  · intro _; exact Packed.cap_0_5_55_0 |>.symm
theorem cell_0_11_55_1_holds : orientation 0 11 55 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_55_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_55_1 |>.symm
  · intro _; exact Packed.cap_0_5_55_1 |>.symm
theorem cell_0_11_56_0_holds : orientation 0 11 56 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_56_0_test
  · intro _; exact Packed.cap_0_3_56_0 |>.symm
  · intro _; exact Packed.cap_0_4_56_0 |>.symm
  · intro _; exact Packed.cap_0_5_56_0 |>.symm
theorem cell_0_11_56_1_holds : orientation 0 11 56 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_56_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_56_1 |>.symm
  · intro _; exact Packed.cap_0_5_56_1 |>.symm
theorem cell_0_11_57_0_holds : orientation 0 11 57 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_57_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_57_0 |>.symm
  · intro _; exact Packed.cap_0_5_57_0 |>.symm
theorem cell_0_11_57_1_holds : orientation 0 11 57 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_57_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_57_1 |>.symm
  · intro _; exact Packed.cap_0_5_57_1 |>.symm
theorem cell_0_11_58_0_holds : orientation 0 11 58 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_58_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_58_0 |>.symm
  · intro _; exact Packed.cap_0_5_58_0 |>.symm
theorem cell_0_11_58_1_holds : orientation 0 11 58 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_58_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_58_1 |>.symm
  · intro _; exact Packed.cap_0_5_58_1 |>.symm
theorem cell_0_11_59_0_holds : orientation 0 11 59 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_59_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_59_0 |>.symm
  · intro _; exact Packed.cap_0_5_59_0 |>.symm
theorem cell_0_11_59_1_holds : orientation 0 11 59 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_59_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_59_1 |>.symm
  · intro _; exact Packed.cap_0_5_59_1 |>.symm
theorem cell_0_11_60_0_holds : orientation 0 11 60 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_60_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_60_0 |>.symm
  · intro _; exact Packed.cap_0_5_60_0 |>.symm
theorem cell_0_11_60_1_holds : orientation 0 11 60 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_60_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_60_1 |>.symm
  · intro _; exact Packed.cap_0_5_60_1 |>.symm
theorem cell_0_11_61_0_holds : orientation 0 11 61 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_61_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_61_0 |>.symm
  · intro _; exact Packed.cap_0_5_61_0 |>.symm
theorem cell_0_11_61_1_holds : orientation 0 11 61 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_61_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_61_1 |>.symm
  · intro _; exact Packed.cap_0_5_61_1 |>.symm
theorem cell_0_11_62_0_holds : orientation 0 11 62 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_62_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_62_0 |>.symm
  · intro _; exact Packed.cap_0_5_62_0 |>.symm
theorem cell_0_11_62_1_holds : orientation 0 11 62 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_62_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_62_1 |>.symm
  · intro _; exact Packed.cap_0_5_62_1 |>.symm
theorem cell_0_11_63_0_holds : orientation 0 11 63 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_63_0_test
  · intro _; exact Packed.cap_0_3_63_0 |>.symm
  · intro _; exact Packed.cap_0_4_63_0 |>.symm
  · intro _; exact Packed.cap_0_5_63_0 |>.symm
theorem cell_0_11_63_1_holds : orientation 0 11 63 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_63_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_63_1 |>.symm
  · intro _; exact Packed.cap_0_5_63_1 |>.symm

theorem cell_0_11_64_0_holds : orientation 0 11 64 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_64_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_64_0 |>.symm
  · intro _; exact Packed.cap_0_5_64_0 |>.symm
theorem cell_0_11_64_1_holds : orientation 0 11 64 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_64_1_test
  · intro _; exact Packed.cap_0_3_64_1 |>.symm
  · intro _; exact Packed.cap_0_4_64_1 |>.symm
  · intro _; exact Packed.cap_0_5_64_1 |>.symm
theorem cell_0_11_65_0_holds : orientation 0 11 65 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_65_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_65_0 |>.symm
  · intro _; exact Packed.cap_0_5_65_0 |>.symm
theorem cell_0_11_65_1_holds : orientation 0 11 65 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_65_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_65_1 |>.symm
  · intro _; exact Packed.cap_0_5_65_1 |>.symm
theorem cell_0_11_66_0_holds : orientation 0 11 66 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_66_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_66_0 |>.symm
  · intro _; exact Packed.cap_0_5_66_0 |>.symm
theorem cell_0_11_66_1_holds : orientation 0 11 66 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_66_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_66_1 |>.symm
  · intro _; exact Packed.cap_0_5_66_1 |>.symm
theorem cell_0_11_67_0_holds : orientation 0 11 67 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_67_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_67_0 |>.symm
  · intro _; exact Packed.cap_0_5_67_0 |>.symm
theorem cell_0_11_67_1_holds : orientation 0 11 67 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_67_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_67_1 |>.symm
  · intro _; exact Packed.cap_0_5_67_1 |>.symm
theorem cell_0_11_68_0_holds : orientation 0 11 68 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_68_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_68_0 |>.symm
  · intro _; exact Packed.cap_0_5_68_0 |>.symm
theorem cell_0_11_68_1_holds : orientation 0 11 68 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_68_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_68_1 |>.symm
  · intro _; exact Packed.cap_0_5_68_1 |>.symm
theorem cell_0_11_69_0_holds : orientation 0 11 69 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_69_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_69_0 |>.symm
  · intro _; exact Packed.cap_0_5_69_0 |>.symm
theorem cell_0_11_69_1_holds : orientation 0 11 69 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_69_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_69_1 |>.symm
  · intro _; exact Packed.cap_0_5_69_1 |>.symm
theorem cell_0_11_70_0_holds : orientation 0 11 70 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_70_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_70_0 |>.symm
  · intro _; exact Packed.cap_0_5_70_0 |>.symm
theorem cell_0_11_70_1_holds : orientation 0 11 70 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_70_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_70_1 |>.symm
  · intro _; exact Packed.cap_0_5_70_1 |>.symm
theorem cell_0_11_71_0_holds : orientation 0 11 71 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_71_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_71_0 |>.symm
  · intro _; exact Packed.cap_0_5_71_0 |>.symm
theorem cell_0_11_71_1_holds : orientation 0 11 71 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_71_1_test
  · intro _; exact Packed.cap_0_3_71_1 |>.symm
  · intro _; exact Packed.cap_0_4_71_1 |>.symm
  · intro _; exact Packed.cap_0_5_71_1 |>.symm
theorem cell_0_11_72_0_holds : orientation 0 11 72 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_72_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_72_0 |>.symm
  · intro _; exact Packed.cap_0_5_72_0 |>.symm
theorem cell_0_11_72_1_holds : orientation 0 11 72 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_72_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_72_1 |>.symm
  · intro _; exact Packed.cap_0_5_72_1 |>.symm
theorem cell_0_11_73_0_holds : orientation 0 11 73 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_73_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_73_0 |>.symm
  · intro _; exact Packed.cap_0_5_73_0 |>.symm
theorem cell_0_11_73_1_holds : orientation 0 11 73 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_73_1_test
  · intro _; exact Packed.cap_0_3_73_1 |>.symm
  · intro _; exact Packed.cap_0_4_73_1 |>.symm
  · intro _; exact Packed.cap_0_5_73_1 |>.symm
theorem cell_0_11_74_0_holds : orientation 0 11 74 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_74_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_74_0 |>.symm
  · intro _; exact Packed.cap_0_5_74_0 |>.symm
theorem cell_0_11_74_1_holds : orientation 0 11 74 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_74_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_74_1 |>.symm
theorem cell_0_11_75_0_holds : orientation 0 11 75 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_75_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_75_0 |>.symm
  · intro _; exact Packed.cap_0_5_75_0 |>.symm
theorem cell_0_11_75_1_holds : orientation 0 11 75 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_75_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_75_1 |>.symm
  · intro _; exact Packed.cap_0_5_75_1 |>.symm
theorem cell_0_11_76_0_holds : orientation 0 11 76 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_76_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_76_0 |>.symm
  · intro _; exact Packed.cap_0_5_76_0 |>.symm
theorem cell_0_11_76_1_holds : orientation 0 11 76 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_76_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_76_1 |>.symm
  · intro _; exact Packed.cap_0_5_76_1 |>.symm
theorem cell_0_11_77_0_holds : orientation 0 11 77 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_77_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_77_0 |>.symm
  · intro _; exact Packed.cap_0_5_77_0 |>.symm
theorem cell_0_11_77_1_holds : orientation 0 11 77 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_77_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_77_1 |>.symm
  · intro _; exact Packed.cap_0_5_77_1 |>.symm
theorem cell_0_11_78_0_holds : orientation 0 11 78 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_78_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_78_0 |>.symm
  · intro _; exact Packed.cap_0_5_78_0 |>.symm
theorem cell_0_11_78_1_holds : orientation 0 11 78 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_78_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_78_1 |>.symm
  · intro _; exact Packed.cap_0_5_78_1 |>.symm
theorem cell_0_11_79_0_holds : orientation 0 11 79 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_79_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_79_0 |>.symm
  · intro _; exact Packed.cap_0_5_79_0 |>.symm
theorem cell_0_11_79_1_holds : orientation 0 11 79 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_79_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_79_1 |>.symm
  · intro _; exact Packed.cap_0_5_79_1 |>.symm

theorem cell_0_11_80_0_holds : orientation 0 11 80 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_80_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_80_0 |>.symm
  · intro _; exact Packed.cap_0_5_80_0 |>.symm
theorem cell_0_11_80_1_holds : orientation 0 11 80 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_80_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_80_1 |>.symm
  · intro _; exact Packed.cap_0_5_80_1 |>.symm
theorem cell_0_11_81_0_holds : orientation 0 11 81 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_81_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_81_0 |>.symm
  · intro _; exact Packed.cap_0_5_81_0 |>.symm
theorem cell_0_11_81_1_holds : orientation 0 11 81 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_81_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_81_1 |>.symm
  · intro _; exact Packed.cap_0_5_81_1 |>.symm
theorem cell_0_11_82_0_holds : orientation 0 11 82 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_82_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_82_0 |>.symm
  · intro _; exact Packed.cap_0_5_82_0 |>.symm
theorem cell_0_11_82_1_holds : orientation 0 11 82 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_82_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_82_1 |>.symm
theorem cell_0_11_83_0_holds : orientation 0 11 83 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_83_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_83_0 |>.symm
  · intro _; exact Packed.cap_0_5_83_0 |>.symm
theorem cell_0_11_83_1_holds : orientation 0 11 83 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_83_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_83_1 |>.symm
  · intro _; exact Packed.cap_0_5_83_1 |>.symm
theorem cell_0_11_84_0_holds : orientation 0 11 84 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_84_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_84_0 |>.symm
theorem cell_0_11_84_1_holds : orientation 0 11 84 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_84_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_84_1 |>.symm
theorem cell_0_11_85_0_holds : orientation 0 11 85 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_85_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_85_0 |>.symm
theorem cell_0_11_85_1_holds : orientation 0 11 85 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_85_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_85_1 |>.symm
theorem cell_0_11_86_0_holds : orientation 0 11 86 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_86_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_86_0 |>.symm
  · intro _; exact Packed.cap_0_5_86_0 |>.symm
theorem cell_0_11_86_1_holds : orientation 0 11 86 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_86_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_86_1 |>.symm
theorem cell_0_11_87_0_holds : orientation 0 11 87 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_87_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_87_0 |>.symm
  · intro _; exact Packed.cap_0_5_87_0 |>.symm
theorem cell_0_11_87_1_holds : orientation 0 11 87 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_87_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_87_1 |>.symm
  · intro _; exact Packed.cap_0_5_87_1 |>.symm
theorem cell_0_11_88_0_holds : orientation 0 11 88 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_88_0_test
  · intro _; exact Packed.cap_0_3_88_0 |>.symm
  · intro _; exact Packed.cap_0_4_88_0 |>.symm
  · intro _; exact Packed.cap_0_5_88_0 |>.symm
theorem cell_0_11_88_1_holds : orientation 0 11 88 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_88_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_88_1 |>.symm
  · intro _; exact Packed.cap_0_5_88_1 |>.symm
theorem cell_0_11_89_0_holds : orientation 0 11 89 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_89_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_89_0 |>.symm
  · intro _; exact Packed.cap_0_5_89_0 |>.symm
theorem cell_0_11_89_1_holds : orientation 0 11 89 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_89_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_89_1 |>.symm
  · intro _; exact Packed.cap_0_5_89_1 |>.symm
theorem cell_0_11_90_0_holds : orientation 0 11 90 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_90_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_90_0 |>.symm
  · intro _; exact Packed.cap_0_5_90_0 |>.symm
theorem cell_0_11_90_1_holds : orientation 0 11 90 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_90_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_90_1 |>.symm
theorem cell_0_11_91_0_holds : orientation 0 11 91 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_91_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_91_0 |>.symm
  · intro _; exact Packed.cap_0_5_91_0 |>.symm
theorem cell_0_11_91_1_holds : orientation 0 11 91 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_91_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_91_1 |>.symm
  · intro _; exact Packed.cap_0_5_91_1 |>.symm
theorem cell_0_11_92_0_holds : orientation 0 11 92 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_92_0_test
  · intro _; exact Packed.cap_0_3_92_0 |>.symm
  · intro _; exact Packed.cap_0_4_92_0 |>.symm
  · intro _; exact Packed.cap_0_5_92_0 |>.symm
theorem cell_0_11_92_1_holds : orientation 0 11 92 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_92_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_92_1 |>.symm
  · intro _; exact Packed.cap_0_5_92_1 |>.symm
theorem cell_0_11_93_0_holds : orientation 0 11 93 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_93_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_93_0 |>.symm
  · intro _; exact Packed.cap_0_5_93_0 |>.symm
theorem cell_0_11_93_1_holds : orientation 0 11 93 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_93_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_93_1 |>.symm
  · intro _; exact Packed.cap_0_5_93_1 |>.symm
theorem cell_0_11_94_0_holds : orientation 0 11 94 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_94_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_94_0 |>.symm
  · intro _; exact Packed.cap_0_5_94_0 |>.symm
theorem cell_0_11_94_1_holds : orientation 0 11 94 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_94_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_94_1 |>.symm
  · intro _; exact Packed.cap_0_5_94_1 |>.symm
theorem cell_0_11_95_0_holds : orientation 0 11 95 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_95_0_test
  · intro _; exact Packed.cap_0_3_95_0 |>.symm
  · intro _; exact Packed.cap_0_4_95_0 |>.symm
  · intro _; exact Packed.cap_0_5_95_0 |>.symm
theorem cell_0_11_95_1_holds : orientation 0 11 95 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_95_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_95_1 |>.symm
  · intro _; exact Packed.cap_0_5_95_1 |>.symm

theorem cell_0_11_96_0_holds : orientation 0 11 96 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_96_0_test
  · intro _; exact Packed.cap_0_3_96_0 |>.symm
  · intro _; exact Packed.cap_0_4_96_0 |>.symm
  · intro _; exact Packed.cap_0_5_96_0 |>.symm
theorem cell_0_11_96_1_holds : orientation 0 11 96 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_96_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_96_1 |>.symm
  · intro _; exact Packed.cap_0_5_96_1 |>.symm
theorem cell_0_11_97_0_holds : orientation 0 11 97 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_97_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_97_0 |>.symm
  · intro _; exact Packed.cap_0_5_97_0 |>.symm
theorem cell_0_11_97_1_holds : orientation 0 11 97 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_97_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_97_1 |>.symm
  · intro _; exact Packed.cap_0_5_97_1 |>.symm
theorem cell_0_11_98_0_holds : orientation 0 11 98 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_98_0_test
  · intro _; exact Packed.cap_0_3_98_0 |>.symm
  · intro _; exact Packed.cap_0_4_98_0 |>.symm
  · intro _; exact Packed.cap_0_5_98_0 |>.symm
theorem cell_0_11_98_1_holds : orientation 0 11 98 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_98_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_98_1 |>.symm
  · intro _; exact Packed.cap_0_5_98_1 |>.symm
theorem cell_0_11_99_0_holds : orientation 0 11 99 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_99_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_99_0 |>.symm
  · intro _; exact Packed.cap_0_5_99_0 |>.symm
theorem cell_0_11_99_1_holds : orientation 0 11 99 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_99_1_test
  · intro _; exact Packed.cap_0_3_99_1 |>.symm
  · intro _; exact Packed.cap_0_4_99_1 |>.symm
  · intro _; exact Packed.cap_0_5_99_1 |>.symm
theorem cell_0_11_100_0_holds : orientation 0 11 100 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_100_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_100_0 |>.symm
  · intro _; exact Packed.cap_0_5_100_0 |>.symm
theorem cell_0_11_100_1_holds : orientation 0 11 100 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_100_1_test
  · intro _; exact Packed.cap_0_3_100_1 |>.symm
  · intro _; exact Packed.cap_0_4_100_1 |>.symm
  · intro _; exact Packed.cap_0_5_100_1 |>.symm
theorem cell_0_11_101_0_holds : orientation 0 11 101 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_101_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_101_0 |>.symm
  · intro _; exact Packed.cap_0_5_101_0 |>.symm
theorem cell_0_11_101_1_holds : orientation 0 11 101 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_101_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_101_1 |>.symm
  · intro _; exact Packed.cap_0_5_101_1 |>.symm
theorem cell_0_11_102_0_holds : orientation 0 11 102 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_102_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_102_0 |>.symm
  · intro _; exact Packed.cap_0_5_102_0 |>.symm
theorem cell_0_11_102_1_holds : orientation 0 11 102 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_102_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_102_1 |>.symm
  · intro _; exact Packed.cap_0_5_102_1 |>.symm
theorem cell_0_11_103_0_holds : orientation 0 11 103 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_103_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_103_0 |>.symm
  · intro _; exact Packed.cap_0_5_103_0 |>.symm
theorem cell_0_11_103_1_holds : orientation 0 11 103 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_103_1_test
  · intro _; exact Packed.cap_0_3_103_1 |>.symm
  · intro _; exact Packed.cap_0_4_103_1 |>.symm
  · intro _; exact Packed.cap_0_5_103_1 |>.symm
theorem cell_0_11_104_0_holds : orientation 0 11 104 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_104_0_test
  · intro _; exact Packed.cap_0_3_104_0 |>.symm
  · intro _; exact Packed.cap_0_4_104_0 |>.symm
  · intro _; exact Packed.cap_0_5_104_0 |>.symm
theorem cell_0_11_104_1_holds : orientation 0 11 104 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_104_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_104_1 |>.symm
  · intro _; exact Packed.cap_0_5_104_1 |>.symm
theorem cell_0_11_105_0_holds : orientation 0 11 105 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_105_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_105_0 |>.symm
  · intro _; exact Packed.cap_0_5_105_0 |>.symm
theorem cell_0_11_105_1_holds : orientation 0 11 105 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_105_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_105_1 |>.symm
  · intro _; exact Packed.cap_0_5_105_1 |>.symm
theorem cell_0_11_106_0_holds : orientation 0 11 106 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_106_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_106_0 |>.symm
theorem cell_0_11_106_1_holds : orientation 0 11 106 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_106_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_0_5_106_1 |>.symm
theorem cell_0_11_107_0_holds : orientation 0 11 107 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_107_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_107_0 |>.symm
  · intro _; exact Packed.cap_0_5_107_0 |>.symm
theorem cell_0_11_107_1_holds : orientation 0 11 107 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_107_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_107_1 |>.symm
  · intro _; exact Packed.cap_0_5_107_1 |>.symm
theorem cell_0_11_108_0_holds : orientation 0 11 108 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_108_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_108_0 |>.symm
  · intro _; exact Packed.cap_0_5_108_0 |>.symm
theorem cell_0_11_108_1_holds : orientation 0 11 108 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_108_1_test
  · intro _; exact Packed.cap_0_3_108_1 |>.symm
  · intro _; exact Packed.cap_0_4_108_1 |>.symm
  · intro _; exact Packed.cap_0_5_108_1 |>.symm
theorem cell_0_11_109_0_holds : orientation 0 11 109 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_109_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_109_0 |>.symm
  · intro _; exact Packed.cap_0_5_109_0 |>.symm
theorem cell_0_11_109_1_holds : orientation 0 11 109 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_109_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_109_1 |>.symm
  · intro _; exact Packed.cap_0_5_109_1 |>.symm
theorem cell_0_11_110_0_holds : orientation 0 11 110 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_110_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_110_0 |>.symm
  · intro _; exact Packed.cap_0_5_110_0 |>.symm
theorem cell_0_11_110_1_holds : orientation 0 11 110 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_110_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_110_1 |>.symm
  · intro _; exact Packed.cap_0_5_110_1 |>.symm
theorem cell_0_11_111_0_holds : orientation 0 11 111 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_111_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_111_0 |>.symm
  · intro _; exact Packed.cap_0_5_111_0 |>.symm
theorem cell_0_11_111_1_holds : orientation 0 11 111 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_111_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_111_1 |>.symm
  · intro _; exact Packed.cap_0_5_111_1 |>.symm

theorem cell_0_11_112_0_holds : orientation 0 11 112 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_112_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_112_0 |>.symm
  · intro _; exact Packed.cap_0_5_112_0 |>.symm
theorem cell_0_11_112_1_holds : orientation 0 11 112 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_112_1_test
  · intro _; exact Packed.cap_0_3_112_1 |>.symm
  · intro _; exact Packed.cap_0_4_112_1 |>.symm
  · intro _; exact Packed.cap_0_5_112_1 |>.symm
theorem cell_0_11_113_0_holds : orientation 0 11 113 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_113_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_113_0 |>.symm
  · intro _; exact Packed.cap_0_5_113_0 |>.symm
theorem cell_0_11_113_1_holds : orientation 0 11 113 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_113_1_test
  · intro _; exact Packed.cap_0_3_113_1 |>.symm
  · intro _; exact Packed.cap_0_4_113_1 |>.symm
  · intro _; exact Packed.cap_0_5_113_1 |>.symm
theorem cell_0_11_114_0_holds : orientation 0 11 114 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_114_0_test
  · intro _; exact Packed.cap_0_3_114_0 |>.symm
  · intro _; exact Packed.cap_0_4_114_0 |>.symm
  · intro _; exact Packed.cap_0_5_114_0 |>.symm
theorem cell_0_11_114_1_holds : orientation 0 11 114 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_114_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_114_1 |>.symm
  · intro _; exact Packed.cap_0_5_114_1 |>.symm
theorem cell_0_11_115_0_holds : orientation 0 11 115 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_115_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_115_0 |>.symm
  · intro _; exact Packed.cap_0_5_115_0 |>.symm
theorem cell_0_11_115_1_holds : orientation 0 11 115 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_115_1_test
  · intro _; exact Packed.cap_0_3_115_1 |>.symm
  · intro _; exact Packed.cap_0_4_115_1 |>.symm
  · intro _; exact Packed.cap_0_5_115_1 |>.symm
theorem cell_0_11_116_0_holds : orientation 0 11 116 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_116_0_test
  · intro _; exact Packed.cap_0_3_116_0 |>.symm
  · intro _; exact Packed.cap_0_4_116_0 |>.symm
  · intro _; exact Packed.cap_0_5_116_0 |>.symm
theorem cell_0_11_116_1_holds : orientation 0 11 116 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_116_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_116_1 |>.symm
  · intro _; exact Packed.cap_0_5_116_1 |>.symm
theorem cell_0_11_117_0_holds : orientation 0 11 117 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_117_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_117_0 |>.symm
  · intro _; exact Packed.cap_0_5_117_0 |>.symm
theorem cell_0_11_117_1_holds : orientation 0 11 117 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_117_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_117_1 |>.symm
  · intro _; exact Packed.cap_0_5_117_1 |>.symm
theorem cell_0_11_118_0_holds : orientation 0 11 118 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_118_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_118_0 |>.symm
  · intro _; exact Packed.cap_0_5_118_0 |>.symm
theorem cell_0_11_118_1_holds : orientation 0 11 118 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_118_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_118_1 |>.symm
  · intro _; exact Packed.cap_0_5_118_1 |>.symm
theorem cell_0_11_119_0_holds : orientation 0 11 119 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_119_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_119_0 |>.symm
  · intro _; exact Packed.cap_0_5_119_0 |>.symm
theorem cell_0_11_119_1_holds : orientation 0 11 119 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_119_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_119_1 |>.symm
  · intro _; exact Packed.cap_0_5_119_1 |>.symm
theorem cell_0_11_120_0_holds : orientation 0 11 120 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_120_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_120_0 |>.symm
  · intro _; exact Packed.cap_0_5_120_0 |>.symm
theorem cell_0_11_120_1_holds : orientation 0 11 120 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_120_1_test
  · intro _; exact Packed.cap_0_3_120_1 |>.symm
  · intro _; exact Packed.cap_0_4_120_1 |>.symm
  · intro _; exact Packed.cap_0_5_120_1 |>.symm
theorem cell_0_11_121_0_holds : orientation 0 11 121 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_121_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_121_0 |>.symm
  · intro _; exact Packed.cap_0_5_121_0 |>.symm
theorem cell_0_11_121_1_holds : orientation 0 11 121 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_121_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_121_1 |>.symm
  · intro _; exact Packed.cap_0_5_121_1 |>.symm
theorem cell_0_11_122_0_holds : orientation 0 11 122 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_122_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_122_0 |>.symm
  · intro _; exact Packed.cap_0_5_122_0 |>.symm
theorem cell_0_11_122_1_holds : orientation 0 11 122 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_122_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_122_1 |>.symm
  · intro _; exact Packed.cap_0_5_122_1 |>.symm
theorem cell_0_11_123_0_holds : orientation 0 11 123 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_123_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_123_0 |>.symm
  · intro _; exact Packed.cap_0_5_123_0 |>.symm
theorem cell_0_11_123_1_holds : orientation 0 11 123 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_123_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_123_1 |>.symm
  · intro _; exact Packed.cap_0_5_123_1 |>.symm
theorem cell_0_11_124_0_holds : orientation 0 11 124 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_124_0_test
  · intro _; exact Packed.cap_0_3_124_0 |>.symm
  · intro _; exact Packed.cap_0_4_124_0 |>.symm
  · intro _; exact Packed.cap_0_5_124_0 |>.symm
theorem cell_0_11_124_1_holds : orientation 0 11 124 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_124_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_124_1 |>.symm
  · intro _; exact Packed.cap_0_5_124_1 |>.symm
theorem cell_0_11_125_0_holds : orientation 0 11 125 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_125_0_test
  · intro _; exact Packed.cap_0_3_125_0 |>.symm
  · intro _; exact Packed.cap_0_4_125_0 |>.symm
  · intro _; exact Packed.cap_0_5_125_0 |>.symm
theorem cell_0_11_125_1_holds : orientation 0 11 125 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_125_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_125_1 |>.symm
  · intro _; exact Packed.cap_0_5_125_1 |>.symm
theorem cell_0_11_126_0_holds : orientation 0 11 126 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_126_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_0_4_126_0 |>.symm
  · intro _; exact Packed.cap_0_5_126_0 |>.symm
theorem cell_0_11_126_1_holds : orientation 0 11 126 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_126_1_test
  · intro _; exact Packed.cap_0_3_126_1 |>.symm
  · intro _; exact Packed.cap_0_4_126_1 |>.symm
  · intro _; exact Packed.cap_0_5_126_1 |>.symm
theorem cell_0_11_127_0_holds : orientation 0 11 127 0 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_127_0_test
  · intro _; exact Packed.cap_0_3_127_0 |>.symm
  · intro _; exact Packed.cap_0_4_127_0 |>.symm
  · intro _; exact Packed.cap_0_5_127_0 |>.symm
theorem cell_0_11_127_1_holds : orientation 0 11 127 1 := by
  apply of_tested _ _ _ _ _ _ cell_0_11_127_1_test
  · intro _; exact Packed.cap_0_3_127_1 |>.symm
  · intro _; exact Packed.cap_0_4_127_1 |>.symm
  · intro _; exact Packed.cap_0_5_127_1 |>.symm

end WangEight.Odd.FloorCheck

namespace WangEight.Odd
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem digits_0_11 : fixedDigitsChecks 0 11 := by
  intro p z
  fin_cases p <;> fin_cases z
  · exact FloorCheck.cell_0_11_0_0_holds
  · exact FloorCheck.cell_0_11_0_1_holds
  · exact FloorCheck.cell_0_11_1_0_holds
  · exact FloorCheck.cell_0_11_1_1_holds
  · exact FloorCheck.cell_0_11_2_0_holds
  · exact FloorCheck.cell_0_11_2_1_holds
  · exact FloorCheck.cell_0_11_3_0_holds
  · exact FloorCheck.cell_0_11_3_1_holds
  · exact FloorCheck.cell_0_11_4_0_holds
  · exact FloorCheck.cell_0_11_4_1_holds
  · exact FloorCheck.cell_0_11_5_0_holds
  · exact FloorCheck.cell_0_11_5_1_holds
  · exact FloorCheck.cell_0_11_6_0_holds
  · exact FloorCheck.cell_0_11_6_1_holds
  · exact FloorCheck.cell_0_11_7_0_holds
  · exact FloorCheck.cell_0_11_7_1_holds
  · exact FloorCheck.cell_0_11_8_0_holds
  · exact FloorCheck.cell_0_11_8_1_holds
  · exact FloorCheck.cell_0_11_9_0_holds
  · exact FloorCheck.cell_0_11_9_1_holds
  · exact FloorCheck.cell_0_11_10_0_holds
  · exact FloorCheck.cell_0_11_10_1_holds
  · exact FloorCheck.cell_0_11_11_0_holds
  · exact FloorCheck.cell_0_11_11_1_holds
  · exact FloorCheck.cell_0_11_12_0_holds
  · exact FloorCheck.cell_0_11_12_1_holds
  · exact FloorCheck.cell_0_11_13_0_holds
  · exact FloorCheck.cell_0_11_13_1_holds
  · exact FloorCheck.cell_0_11_14_0_holds
  · exact FloorCheck.cell_0_11_14_1_holds
  · exact FloorCheck.cell_0_11_15_0_holds
  · exact FloorCheck.cell_0_11_15_1_holds
  · exact FloorCheck.cell_0_11_16_0_holds
  · exact FloorCheck.cell_0_11_16_1_holds
  · exact FloorCheck.cell_0_11_17_0_holds
  · exact FloorCheck.cell_0_11_17_1_holds
  · exact FloorCheck.cell_0_11_18_0_holds
  · exact FloorCheck.cell_0_11_18_1_holds
  · exact FloorCheck.cell_0_11_19_0_holds
  · exact FloorCheck.cell_0_11_19_1_holds
  · exact FloorCheck.cell_0_11_20_0_holds
  · exact FloorCheck.cell_0_11_20_1_holds
  · exact FloorCheck.cell_0_11_21_0_holds
  · exact FloorCheck.cell_0_11_21_1_holds
  · exact FloorCheck.cell_0_11_22_0_holds
  · exact FloorCheck.cell_0_11_22_1_holds
  · exact FloorCheck.cell_0_11_23_0_holds
  · exact FloorCheck.cell_0_11_23_1_holds
  · exact FloorCheck.cell_0_11_24_0_holds
  · exact FloorCheck.cell_0_11_24_1_holds
  · exact FloorCheck.cell_0_11_25_0_holds
  · exact FloorCheck.cell_0_11_25_1_holds
  · exact FloorCheck.cell_0_11_26_0_holds
  · exact FloorCheck.cell_0_11_26_1_holds
  · exact FloorCheck.cell_0_11_27_0_holds
  · exact FloorCheck.cell_0_11_27_1_holds
  · exact FloorCheck.cell_0_11_28_0_holds
  · exact FloorCheck.cell_0_11_28_1_holds
  · exact FloorCheck.cell_0_11_29_0_holds
  · exact FloorCheck.cell_0_11_29_1_holds
  · exact FloorCheck.cell_0_11_30_0_holds
  · exact FloorCheck.cell_0_11_30_1_holds
  · exact FloorCheck.cell_0_11_31_0_holds
  · exact FloorCheck.cell_0_11_31_1_holds
  · exact FloorCheck.cell_0_11_32_0_holds
  · exact FloorCheck.cell_0_11_32_1_holds
  · exact FloorCheck.cell_0_11_33_0_holds
  · exact FloorCheck.cell_0_11_33_1_holds
  · exact FloorCheck.cell_0_11_34_0_holds
  · exact FloorCheck.cell_0_11_34_1_holds
  · exact FloorCheck.cell_0_11_35_0_holds
  · exact FloorCheck.cell_0_11_35_1_holds
  · exact FloorCheck.cell_0_11_36_0_holds
  · exact FloorCheck.cell_0_11_36_1_holds
  · exact FloorCheck.cell_0_11_37_0_holds
  · exact FloorCheck.cell_0_11_37_1_holds
  · exact FloorCheck.cell_0_11_38_0_holds
  · exact FloorCheck.cell_0_11_38_1_holds
  · exact FloorCheck.cell_0_11_39_0_holds
  · exact FloorCheck.cell_0_11_39_1_holds
  · exact FloorCheck.cell_0_11_40_0_holds
  · exact FloorCheck.cell_0_11_40_1_holds
  · exact FloorCheck.cell_0_11_41_0_holds
  · exact FloorCheck.cell_0_11_41_1_holds
  · exact FloorCheck.cell_0_11_42_0_holds
  · exact FloorCheck.cell_0_11_42_1_holds
  · exact FloorCheck.cell_0_11_43_0_holds
  · exact FloorCheck.cell_0_11_43_1_holds
  · exact FloorCheck.cell_0_11_44_0_holds
  · exact FloorCheck.cell_0_11_44_1_holds
  · exact FloorCheck.cell_0_11_45_0_holds
  · exact FloorCheck.cell_0_11_45_1_holds
  · exact FloorCheck.cell_0_11_46_0_holds
  · exact FloorCheck.cell_0_11_46_1_holds
  · exact FloorCheck.cell_0_11_47_0_holds
  · exact FloorCheck.cell_0_11_47_1_holds
  · exact FloorCheck.cell_0_11_48_0_holds
  · exact FloorCheck.cell_0_11_48_1_holds
  · exact FloorCheck.cell_0_11_49_0_holds
  · exact FloorCheck.cell_0_11_49_1_holds
  · exact FloorCheck.cell_0_11_50_0_holds
  · exact FloorCheck.cell_0_11_50_1_holds
  · exact FloorCheck.cell_0_11_51_0_holds
  · exact FloorCheck.cell_0_11_51_1_holds
  · exact FloorCheck.cell_0_11_52_0_holds
  · exact FloorCheck.cell_0_11_52_1_holds
  · exact FloorCheck.cell_0_11_53_0_holds
  · exact FloorCheck.cell_0_11_53_1_holds
  · exact FloorCheck.cell_0_11_54_0_holds
  · exact FloorCheck.cell_0_11_54_1_holds
  · exact FloorCheck.cell_0_11_55_0_holds
  · exact FloorCheck.cell_0_11_55_1_holds
  · exact FloorCheck.cell_0_11_56_0_holds
  · exact FloorCheck.cell_0_11_56_1_holds
  · exact FloorCheck.cell_0_11_57_0_holds
  · exact FloorCheck.cell_0_11_57_1_holds
  · exact FloorCheck.cell_0_11_58_0_holds
  · exact FloorCheck.cell_0_11_58_1_holds
  · exact FloorCheck.cell_0_11_59_0_holds
  · exact FloorCheck.cell_0_11_59_1_holds
  · exact FloorCheck.cell_0_11_60_0_holds
  · exact FloorCheck.cell_0_11_60_1_holds
  · exact FloorCheck.cell_0_11_61_0_holds
  · exact FloorCheck.cell_0_11_61_1_holds
  · exact FloorCheck.cell_0_11_62_0_holds
  · exact FloorCheck.cell_0_11_62_1_holds
  · exact FloorCheck.cell_0_11_63_0_holds
  · exact FloorCheck.cell_0_11_63_1_holds
  · exact FloorCheck.cell_0_11_64_0_holds
  · exact FloorCheck.cell_0_11_64_1_holds
  · exact FloorCheck.cell_0_11_65_0_holds
  · exact FloorCheck.cell_0_11_65_1_holds
  · exact FloorCheck.cell_0_11_66_0_holds
  · exact FloorCheck.cell_0_11_66_1_holds
  · exact FloorCheck.cell_0_11_67_0_holds
  · exact FloorCheck.cell_0_11_67_1_holds
  · exact FloorCheck.cell_0_11_68_0_holds
  · exact FloorCheck.cell_0_11_68_1_holds
  · exact FloorCheck.cell_0_11_69_0_holds
  · exact FloorCheck.cell_0_11_69_1_holds
  · exact FloorCheck.cell_0_11_70_0_holds
  · exact FloorCheck.cell_0_11_70_1_holds
  · exact FloorCheck.cell_0_11_71_0_holds
  · exact FloorCheck.cell_0_11_71_1_holds
  · exact FloorCheck.cell_0_11_72_0_holds
  · exact FloorCheck.cell_0_11_72_1_holds
  · exact FloorCheck.cell_0_11_73_0_holds
  · exact FloorCheck.cell_0_11_73_1_holds
  · exact FloorCheck.cell_0_11_74_0_holds
  · exact FloorCheck.cell_0_11_74_1_holds
  · exact FloorCheck.cell_0_11_75_0_holds
  · exact FloorCheck.cell_0_11_75_1_holds
  · exact FloorCheck.cell_0_11_76_0_holds
  · exact FloorCheck.cell_0_11_76_1_holds
  · exact FloorCheck.cell_0_11_77_0_holds
  · exact FloorCheck.cell_0_11_77_1_holds
  · exact FloorCheck.cell_0_11_78_0_holds
  · exact FloorCheck.cell_0_11_78_1_holds
  · exact FloorCheck.cell_0_11_79_0_holds
  · exact FloorCheck.cell_0_11_79_1_holds
  · exact FloorCheck.cell_0_11_80_0_holds
  · exact FloorCheck.cell_0_11_80_1_holds
  · exact FloorCheck.cell_0_11_81_0_holds
  · exact FloorCheck.cell_0_11_81_1_holds
  · exact FloorCheck.cell_0_11_82_0_holds
  · exact FloorCheck.cell_0_11_82_1_holds
  · exact FloorCheck.cell_0_11_83_0_holds
  · exact FloorCheck.cell_0_11_83_1_holds
  · exact FloorCheck.cell_0_11_84_0_holds
  · exact FloorCheck.cell_0_11_84_1_holds
  · exact FloorCheck.cell_0_11_85_0_holds
  · exact FloorCheck.cell_0_11_85_1_holds
  · exact FloorCheck.cell_0_11_86_0_holds
  · exact FloorCheck.cell_0_11_86_1_holds
  · exact FloorCheck.cell_0_11_87_0_holds
  · exact FloorCheck.cell_0_11_87_1_holds
  · exact FloorCheck.cell_0_11_88_0_holds
  · exact FloorCheck.cell_0_11_88_1_holds
  · exact FloorCheck.cell_0_11_89_0_holds
  · exact FloorCheck.cell_0_11_89_1_holds
  · exact FloorCheck.cell_0_11_90_0_holds
  · exact FloorCheck.cell_0_11_90_1_holds
  · exact FloorCheck.cell_0_11_91_0_holds
  · exact FloorCheck.cell_0_11_91_1_holds
  · exact FloorCheck.cell_0_11_92_0_holds
  · exact FloorCheck.cell_0_11_92_1_holds
  · exact FloorCheck.cell_0_11_93_0_holds
  · exact FloorCheck.cell_0_11_93_1_holds
  · exact FloorCheck.cell_0_11_94_0_holds
  · exact FloorCheck.cell_0_11_94_1_holds
  · exact FloorCheck.cell_0_11_95_0_holds
  · exact FloorCheck.cell_0_11_95_1_holds
  · exact FloorCheck.cell_0_11_96_0_holds
  · exact FloorCheck.cell_0_11_96_1_holds
  · exact FloorCheck.cell_0_11_97_0_holds
  · exact FloorCheck.cell_0_11_97_1_holds
  · exact FloorCheck.cell_0_11_98_0_holds
  · exact FloorCheck.cell_0_11_98_1_holds
  · exact FloorCheck.cell_0_11_99_0_holds
  · exact FloorCheck.cell_0_11_99_1_holds
  · exact FloorCheck.cell_0_11_100_0_holds
  · exact FloorCheck.cell_0_11_100_1_holds
  · exact FloorCheck.cell_0_11_101_0_holds
  · exact FloorCheck.cell_0_11_101_1_holds
  · exact FloorCheck.cell_0_11_102_0_holds
  · exact FloorCheck.cell_0_11_102_1_holds
  · exact FloorCheck.cell_0_11_103_0_holds
  · exact FloorCheck.cell_0_11_103_1_holds
  · exact FloorCheck.cell_0_11_104_0_holds
  · exact FloorCheck.cell_0_11_104_1_holds
  · exact FloorCheck.cell_0_11_105_0_holds
  · exact FloorCheck.cell_0_11_105_1_holds
  · exact FloorCheck.cell_0_11_106_0_holds
  · exact FloorCheck.cell_0_11_106_1_holds
  · exact FloorCheck.cell_0_11_107_0_holds
  · exact FloorCheck.cell_0_11_107_1_holds
  · exact FloorCheck.cell_0_11_108_0_holds
  · exact FloorCheck.cell_0_11_108_1_holds
  · exact FloorCheck.cell_0_11_109_0_holds
  · exact FloorCheck.cell_0_11_109_1_holds
  · exact FloorCheck.cell_0_11_110_0_holds
  · exact FloorCheck.cell_0_11_110_1_holds
  · exact FloorCheck.cell_0_11_111_0_holds
  · exact FloorCheck.cell_0_11_111_1_holds
  · exact FloorCheck.cell_0_11_112_0_holds
  · exact FloorCheck.cell_0_11_112_1_holds
  · exact FloorCheck.cell_0_11_113_0_holds
  · exact FloorCheck.cell_0_11_113_1_holds
  · exact FloorCheck.cell_0_11_114_0_holds
  · exact FloorCheck.cell_0_11_114_1_holds
  · exact FloorCheck.cell_0_11_115_0_holds
  · exact FloorCheck.cell_0_11_115_1_holds
  · exact FloorCheck.cell_0_11_116_0_holds
  · exact FloorCheck.cell_0_11_116_1_holds
  · exact FloorCheck.cell_0_11_117_0_holds
  · exact FloorCheck.cell_0_11_117_1_holds
  · exact FloorCheck.cell_0_11_118_0_holds
  · exact FloorCheck.cell_0_11_118_1_holds
  · exact FloorCheck.cell_0_11_119_0_holds
  · exact FloorCheck.cell_0_11_119_1_holds
  · exact FloorCheck.cell_0_11_120_0_holds
  · exact FloorCheck.cell_0_11_120_1_holds
  · exact FloorCheck.cell_0_11_121_0_holds
  · exact FloorCheck.cell_0_11_121_1_holds
  · exact FloorCheck.cell_0_11_122_0_holds
  · exact FloorCheck.cell_0_11_122_1_holds
  · exact FloorCheck.cell_0_11_123_0_holds
  · exact FloorCheck.cell_0_11_123_1_holds
  · exact FloorCheck.cell_0_11_124_0_holds
  · exact FloorCheck.cell_0_11_124_1_holds
  · exact FloorCheck.cell_0_11_125_0_holds
  · exact FloorCheck.cell_0_11_125_1_holds
  · exact FloorCheck.cell_0_11_126_0_holds
  · exact FloorCheck.cell_0_11_126_1_holds
  · exact FloorCheck.cell_0_11_127_0_holds
  · exact FloorCheck.cell_0_11_127_1_holds

end WangEight.Odd
