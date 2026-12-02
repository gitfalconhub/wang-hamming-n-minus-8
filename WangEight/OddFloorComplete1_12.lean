import WangEight.OddFloorLanes
import WangEight.OddSharedCaps0_1
import WangEight.OddFloorData1_12

namespace WangEight.Odd.FloorCheck
open Middle

theorem cell_1_12_0_0_holds : orientation 1 12 0 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_0_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_0_0 |>.symm
theorem cell_1_12_0_1_holds : orientation 1 12 0 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_0_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_0_1 |>.symm
  · intro _; exact Packed.cap_1_5_0_1 |>.symm
theorem cell_1_12_1_0_holds : orientation 1 12 1 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_1_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_1_0 |>.symm
  · intro _; exact Packed.cap_1_5_1_0 |>.symm
theorem cell_1_12_1_1_holds : orientation 1 12 1 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_1_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_1_1 |>.symm
  · intro _; exact Packed.cap_1_5_1_1 |>.symm
theorem cell_1_12_2_0_holds : orientation 1 12 2 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_2_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_2_0 |>.symm
  · intro _; exact Packed.cap_1_5_2_0 |>.symm
theorem cell_1_12_2_1_holds : orientation 1 12 2 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_2_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_2_1 |>.symm
  · intro _; exact Packed.cap_1_5_2_1 |>.symm
theorem cell_1_12_3_0_holds : orientation 1 12 3 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_3_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_3_0 |>.symm
  · intro _; exact Packed.cap_1_5_3_0 |>.symm
theorem cell_1_12_3_1_holds : orientation 1 12 3 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_3_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_3_1 |>.symm
  · intro _; exact Packed.cap_1_5_3_1 |>.symm
theorem cell_1_12_4_0_holds : orientation 1 12 4 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_4_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_4_0 |>.symm
theorem cell_1_12_4_1_holds : orientation 1 12 4 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_4_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_4_1 |>.symm
  · intro _; exact Packed.cap_1_5_4_1 |>.symm
theorem cell_1_12_5_0_holds : orientation 1 12 5 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_5_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_5_0 |>.symm
theorem cell_1_12_5_1_holds : orientation 1 12 5 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_5_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_5_1 |>.symm
theorem cell_1_12_6_0_holds : orientation 1 12 6 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_6_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_6_0 |>.symm
  · intro _; exact Packed.cap_1_5_6_0 |>.symm
theorem cell_1_12_6_1_holds : orientation 1 12 6 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_6_1_test
  · intro _; exact Packed.cap_1_3_6_1 |>.symm
  · intro _; exact Packed.cap_1_4_6_1 |>.symm
  · intro _; exact Packed.cap_1_5_6_1 |>.symm
theorem cell_1_12_7_0_holds : orientation 1 12 7 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_7_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_7_0 |>.symm
  · intro _; exact Packed.cap_1_5_7_0 |>.symm
theorem cell_1_12_7_1_holds : orientation 1 12 7 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_7_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_7_1 |>.symm
  · intro _; exact Packed.cap_1_5_7_1 |>.symm
theorem cell_1_12_8_0_holds : orientation 1 12 8 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_8_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_8_0 |>.symm
  · intro _; exact Packed.cap_1_5_8_0 |>.symm
theorem cell_1_12_8_1_holds : orientation 1 12 8 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_8_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_8_1 |>.symm
  · intro _; exact Packed.cap_1_5_8_1 |>.symm
theorem cell_1_12_9_0_holds : orientation 1 12 9 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_9_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_9_0 |>.symm
theorem cell_1_12_9_1_holds : orientation 1 12 9 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_9_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_9_1 |>.symm
  · intro _; exact Packed.cap_1_5_9_1 |>.symm
theorem cell_1_12_10_0_holds : orientation 1 12 10 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_10_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_10_0 |>.symm
theorem cell_1_12_10_1_holds : orientation 1 12 10 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_10_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_10_1 |>.symm
theorem cell_1_12_11_0_holds : orientation 1 12 11 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_11_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_11_0 |>.symm
theorem cell_1_12_11_1_holds : orientation 1 12 11 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_11_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_11_1 |>.symm
theorem cell_1_12_12_0_holds : orientation 1 12 12 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_12_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_12_0 |>.symm
  · intro _; exact Packed.cap_1_5_12_0 |>.symm
theorem cell_1_12_12_1_holds : orientation 1 12 12 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_12_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_12_1 |>.symm
  · intro _; exact Packed.cap_1_5_12_1 |>.symm
theorem cell_1_12_13_0_holds : orientation 1 12 13 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_13_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_13_0 |>.symm
theorem cell_1_12_13_1_holds : orientation 1 12 13 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_13_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_13_1 |>.symm
  · intro _; exact Packed.cap_1_5_13_1 |>.symm
theorem cell_1_12_14_0_holds : orientation 1 12 14 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_14_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_14_0 |>.symm
  · intro _; exact Packed.cap_1_5_14_0 |>.symm
theorem cell_1_12_14_1_holds : orientation 1 12 14 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_14_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_14_1 |>.symm
  · intro _; exact Packed.cap_1_5_14_1 |>.symm
theorem cell_1_12_15_0_holds : orientation 1 12 15 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_15_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_15_0 |>.symm
  · intro _; exact Packed.cap_1_5_15_0 |>.symm
theorem cell_1_12_15_1_holds : orientation 1 12 15 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_15_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_15_1 |>.symm
  · intro _; exact Packed.cap_1_5_15_1 |>.symm

theorem cell_1_12_16_0_holds : orientation 1 12 16 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_16_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_16_0 |>.symm
theorem cell_1_12_16_1_holds : orientation 1 12 16 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_16_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_16_1 |>.symm
  · intro _; exact Packed.cap_1_5_16_1 |>.symm
theorem cell_1_12_17_0_holds : orientation 1 12 17 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_17_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_17_0 |>.symm
theorem cell_1_12_17_1_holds : orientation 1 12 17 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_17_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_17_1 |>.symm
theorem cell_1_12_18_0_holds : orientation 1 12 18 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_18_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_18_0 |>.symm
theorem cell_1_12_18_1_holds : orientation 1 12 18 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_18_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_18_1 |>.symm
theorem cell_1_12_19_0_holds : orientation 1 12 19 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_19_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_19_0 |>.symm
  · intro _; exact Packed.cap_1_5_19_0 |>.symm
theorem cell_1_12_19_1_holds : orientation 1 12 19 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_19_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_19_1 |>.symm
  · intro _; exact Packed.cap_1_5_19_1 |>.symm
theorem cell_1_12_20_0_holds : orientation 1 12 20 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_20_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_20_0 |>.symm
theorem cell_1_12_20_1_holds : orientation 1 12 20 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_20_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_20_1 |>.symm
theorem cell_1_12_21_0_holds : orientation 1 12 21 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_21_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_21_0 |>.symm
theorem cell_1_12_21_1_holds : orientation 1 12 21 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_21_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_21_1 |>.symm
theorem cell_1_12_22_0_holds : orientation 1 12 22 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_22_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_22_0 |>.symm
theorem cell_1_12_22_1_holds : orientation 1 12 22 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_22_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_22_1 |>.symm
theorem cell_1_12_23_0_holds : orientation 1 12 23 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_23_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_23_0 |>.symm
theorem cell_1_12_23_1_holds : orientation 1 12 23 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_23_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_23_1 |>.symm
theorem cell_1_12_24_0_holds : orientation 1 12 24 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_24_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_24_0 |>.symm
  · intro _; exact Packed.cap_1_5_24_0 |>.symm
theorem cell_1_12_24_1_holds : orientation 1 12 24 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_24_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_24_1 |>.symm
  · intro _; exact Packed.cap_1_5_24_1 |>.symm
theorem cell_1_12_25_0_holds : orientation 1 12 25 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_25_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_25_0 |>.symm
theorem cell_1_12_25_1_holds : orientation 1 12 25 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_25_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_25_1 |>.symm
  · intro _; exact Packed.cap_1_5_25_1 |>.symm
theorem cell_1_12_26_0_holds : orientation 1 12 26 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_26_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_26_0 |>.symm
theorem cell_1_12_26_1_holds : orientation 1 12 26 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_26_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_26_1 |>.symm
theorem cell_1_12_27_0_holds : orientation 1 12 27 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_27_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_27_0 |>.symm
  · intro _; exact Packed.cap_1_5_27_0 |>.symm
theorem cell_1_12_27_1_holds : orientation 1 12 27 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_27_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_27_1 |>.symm
  · intro _; exact Packed.cap_1_5_27_1 |>.symm
theorem cell_1_12_28_0_holds : orientation 1 12 28 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_28_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_28_0 |>.symm
  · intro _; exact Packed.cap_1_5_28_0 |>.symm
theorem cell_1_12_28_1_holds : orientation 1 12 28 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_28_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_28_1 |>.symm
theorem cell_1_12_29_0_holds : orientation 1 12 29 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_29_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_29_0 |>.symm
theorem cell_1_12_29_1_holds : orientation 1 12 29 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_29_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_29_1 |>.symm
theorem cell_1_12_30_0_holds : orientation 1 12 30 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_30_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_30_0 |>.symm
  · intro _; exact Packed.cap_1_5_30_0 |>.symm
theorem cell_1_12_30_1_holds : orientation 1 12 30 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_30_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_30_1 |>.symm
  · intro _; exact Packed.cap_1_5_30_1 |>.symm
theorem cell_1_12_31_0_holds : orientation 1 12 31 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_31_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_31_0 |>.symm
  · intro _; exact Packed.cap_1_5_31_0 |>.symm
theorem cell_1_12_31_1_holds : orientation 1 12 31 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_31_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_31_1 |>.symm
  · intro _; exact Packed.cap_1_5_31_1 |>.symm

theorem cell_1_12_32_0_holds : orientation 1 12 32 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_32_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_32_0 |>.symm
  · intro _; exact Packed.cap_1_5_32_0 |>.symm
theorem cell_1_12_32_1_holds : orientation 1 12 32 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_32_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_32_1 |>.symm
  · intro _; exact Packed.cap_1_5_32_1 |>.symm
theorem cell_1_12_33_0_holds : orientation 1 12 33 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_33_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_33_0 |>.symm
theorem cell_1_12_33_1_holds : orientation 1 12 33 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_33_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_33_1 |>.symm
theorem cell_1_12_34_0_holds : orientation 1 12 34 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_34_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_34_0 |>.symm
theorem cell_1_12_34_1_holds : orientation 1 12 34 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_34_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_34_1 |>.symm
theorem cell_1_12_35_0_holds : orientation 1 12 35 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_35_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_35_0 |>.symm
theorem cell_1_12_35_1_holds : orientation 1 12 35 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_35_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_35_1 |>.symm
theorem cell_1_12_36_0_holds : orientation 1 12 36 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_36_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_36_0 |>.symm
theorem cell_1_12_36_1_holds : orientation 1 12 36 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_36_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_36_1 |>.symm
theorem cell_1_12_37_0_holds : orientation 1 12 37 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_37_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_37_0 |>.symm
theorem cell_1_12_37_1_holds : orientation 1 12 37 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_37_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_37_1 |>.symm
theorem cell_1_12_38_0_holds : orientation 1 12 38 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_38_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_38_0 |>.symm
theorem cell_1_12_38_1_holds : orientation 1 12 38 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_38_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_38_1 |>.symm
theorem cell_1_12_39_0_holds : orientation 1 12 39 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_39_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_39_0 |>.symm
theorem cell_1_12_39_1_holds : orientation 1 12 39 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_39_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_39_1 |>.symm
  · intro _; exact Packed.cap_1_5_39_1 |>.symm
theorem cell_1_12_40_0_holds : orientation 1 12 40 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_40_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_40_0 |>.symm
theorem cell_1_12_40_1_holds : orientation 1 12 40 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_40_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_40_1 |>.symm
theorem cell_1_12_41_0_holds : orientation 1 12 41 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_41_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_41_0 |>.symm
theorem cell_1_12_41_1_holds : orientation 1 12 41 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_41_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_41_1 |>.symm
theorem cell_1_12_42_0_holds : orientation 1 12 42 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_42_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_42_0 |>.symm
theorem cell_1_12_42_1_holds : orientation 1 12 42 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_42_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_42_1 |>.symm
theorem cell_1_12_43_0_holds : orientation 1 12 43 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_43_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_43_0 |>.symm
theorem cell_1_12_43_1_holds : orientation 1 12 43 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_43_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_43_1 |>.symm
theorem cell_1_12_44_0_holds : orientation 1 12 44 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_44_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_44_0 |>.symm
theorem cell_1_12_44_1_holds : orientation 1 12 44 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_44_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_44_1 |>.symm
theorem cell_1_12_45_0_holds : orientation 1 12 45 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_45_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_45_0 |>.symm
theorem cell_1_12_45_1_holds : orientation 1 12 45 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_45_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_45_1 |>.symm
theorem cell_1_12_46_0_holds : orientation 1 12 46 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_46_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_46_0 |>.symm
theorem cell_1_12_46_1_holds : orientation 1 12 46 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_46_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_46_1 |>.symm
theorem cell_1_12_47_0_holds : orientation 1 12 47 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_47_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_47_0 |>.symm
theorem cell_1_12_47_1_holds : orientation 1 12 47 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_47_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_47_1 |>.symm

theorem cell_1_12_48_0_holds : orientation 1 12 48 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_48_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_48_0 |>.symm
  · intro _; exact Packed.cap_1_5_48_0 |>.symm
theorem cell_1_12_48_1_holds : orientation 1 12 48 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_48_1_test
  · intro _; exact Packed.cap_1_3_48_1 |>.symm
  · intro _; exact Packed.cap_1_4_48_1 |>.symm
  · intro _; exact Packed.cap_1_5_48_1 |>.symm
theorem cell_1_12_49_0_holds : orientation 1 12 49 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_49_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_49_0 |>.symm
theorem cell_1_12_49_1_holds : orientation 1 12 49 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_49_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_49_1 |>.symm
theorem cell_1_12_50_0_holds : orientation 1 12 50 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_50_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_50_0 |>.symm
theorem cell_1_12_50_1_holds : orientation 1 12 50 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_50_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_50_1 |>.symm
theorem cell_1_12_51_0_holds : orientation 1 12 51 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_51_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_51_0 |>.symm
theorem cell_1_12_51_1_holds : orientation 1 12 51 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_51_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_51_1 |>.symm
  · intro _; exact Packed.cap_1_5_51_1 |>.symm
theorem cell_1_12_52_0_holds : orientation 1 12 52 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_52_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_52_0 |>.symm
theorem cell_1_12_52_1_holds : orientation 1 12 52 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_52_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_52_1 |>.symm
theorem cell_1_12_53_0_holds : orientation 1 12 53 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_53_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_53_0 |>.symm
theorem cell_1_12_53_1_holds : orientation 1 12 53 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_53_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_53_1 |>.symm
theorem cell_1_12_54_0_holds : orientation 1 12 54 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_54_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_54_0 |>.symm
  · intro _; exact Packed.cap_1_5_54_0 |>.symm
theorem cell_1_12_54_1_holds : orientation 1 12 54 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_54_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_54_1 |>.symm
theorem cell_1_12_55_0_holds : orientation 1 12 55 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_55_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_55_0 |>.symm
theorem cell_1_12_55_1_holds : orientation 1 12 55 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_55_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_55_1 |>.symm
  · intro _; exact Packed.cap_1_5_55_1 |>.symm
theorem cell_1_12_56_0_holds : orientation 1 12 56 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_56_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_56_0 |>.symm
  · intro _; exact Packed.cap_1_5_56_0 |>.symm
theorem cell_1_12_56_1_holds : orientation 1 12 56 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_56_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_56_1 |>.symm
  · intro _; exact Packed.cap_1_5_56_1 |>.symm
theorem cell_1_12_57_0_holds : orientation 1 12 57 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_57_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_57_0 |>.symm
theorem cell_1_12_57_1_holds : orientation 1 12 57 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_57_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_57_1 |>.symm
theorem cell_1_12_58_0_holds : orientation 1 12 58 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_58_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_58_0 |>.symm
theorem cell_1_12_58_1_holds : orientation 1 12 58 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_58_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_58_1 |>.symm
theorem cell_1_12_59_0_holds : orientation 1 12 59 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_59_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_59_0 |>.symm
theorem cell_1_12_59_1_holds : orientation 1 12 59 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_59_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_59_1 |>.symm
theorem cell_1_12_60_0_holds : orientation 1 12 60 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_60_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_60_0 |>.symm
  · intro _; exact Packed.cap_1_5_60_0 |>.symm
theorem cell_1_12_60_1_holds : orientation 1 12 60 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_60_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_60_1 |>.symm
  · intro _; exact Packed.cap_1_5_60_1 |>.symm
theorem cell_1_12_61_0_holds : orientation 1 12 61 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_61_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_61_0 |>.symm
theorem cell_1_12_61_1_holds : orientation 1 12 61 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_61_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_61_1 |>.symm
theorem cell_1_12_62_0_holds : orientation 1 12 62 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_62_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_62_0 |>.symm
theorem cell_1_12_62_1_holds : orientation 1 12 62 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_62_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_62_1 |>.symm
  · intro _; exact Packed.cap_1_5_62_1 |>.symm
theorem cell_1_12_63_0_holds : orientation 1 12 63 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_63_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_63_0 |>.symm
  · intro _; exact Packed.cap_1_5_63_0 |>.symm
theorem cell_1_12_63_1_holds : orientation 1 12 63 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_63_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_63_1 |>.symm
  · intro _; exact Packed.cap_1_5_63_1 |>.symm

theorem cell_1_12_64_0_holds : orientation 1 12 64 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_64_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_64_0 |>.symm
  · intro _; exact Packed.cap_1_5_64_0 |>.symm
theorem cell_1_12_64_1_holds : orientation 1 12 64 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_64_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_64_1 |>.symm
  · intro _; exact Packed.cap_1_5_64_1 |>.symm
theorem cell_1_12_65_0_holds : orientation 1 12 65 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_65_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_65_0 |>.symm
  · intro _; exact Packed.cap_1_5_65_0 |>.symm
theorem cell_1_12_65_1_holds : orientation 1 12 65 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_65_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_65_1 |>.symm
theorem cell_1_12_66_0_holds : orientation 1 12 66 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_66_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_66_0 |>.symm
theorem cell_1_12_66_1_holds : orientation 1 12 66 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_66_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_66_1 |>.symm
theorem cell_1_12_67_0_holds : orientation 1 12 67 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_67_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_67_0 |>.symm
  · intro _; exact Packed.cap_1_5_67_0 |>.symm
theorem cell_1_12_67_1_holds : orientation 1 12 67 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_67_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_67_1 |>.symm
  · intro _; exact Packed.cap_1_5_67_1 |>.symm
theorem cell_1_12_68_0_holds : orientation 1 12 68 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_68_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_68_0 |>.symm
theorem cell_1_12_68_1_holds : orientation 1 12 68 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_68_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_68_1 |>.symm
theorem cell_1_12_69_0_holds : orientation 1 12 69 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_69_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_69_0 |>.symm
theorem cell_1_12_69_1_holds : orientation 1 12 69 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_69_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_69_1 |>.symm
theorem cell_1_12_70_0_holds : orientation 1 12 70 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_70_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_70_0 |>.symm
theorem cell_1_12_70_1_holds : orientation 1 12 70 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_70_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_70_1 |>.symm
theorem cell_1_12_71_0_holds : orientation 1 12 71 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_71_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_71_0 |>.symm
  · intro _; exact Packed.cap_1_5_71_0 |>.symm
theorem cell_1_12_71_1_holds : orientation 1 12 71 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_71_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_71_1 |>.symm
  · intro _; exact Packed.cap_1_5_71_1 |>.symm
theorem cell_1_12_72_0_holds : orientation 1 12 72 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_72_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_72_0 |>.symm
  · intro _; exact Packed.cap_1_5_72_0 |>.symm
theorem cell_1_12_72_1_holds : orientation 1 12 72 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_72_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_72_1 |>.symm
theorem cell_1_12_73_0_holds : orientation 1 12 73 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_73_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_73_0 |>.symm
theorem cell_1_12_73_1_holds : orientation 1 12 73 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_73_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_73_1 |>.symm
  · intro _; exact Packed.cap_1_5_73_1 |>.symm
theorem cell_1_12_74_0_holds : orientation 1 12 74 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_74_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_74_0 |>.symm
theorem cell_1_12_74_1_holds : orientation 1 12 74 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_74_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_74_1 |>.symm
theorem cell_1_12_75_0_holds : orientation 1 12 75 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_75_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_75_0 |>.symm
theorem cell_1_12_75_1_holds : orientation 1 12 75 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_75_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_75_1 |>.symm
theorem cell_1_12_76_0_holds : orientation 1 12 76 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_76_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_76_0 |>.symm
  · intro _; exact Packed.cap_1_5_76_0 |>.symm
theorem cell_1_12_76_1_holds : orientation 1 12 76 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_76_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_76_1 |>.symm
theorem cell_1_12_77_0_holds : orientation 1 12 77 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_77_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_77_0 |>.symm
theorem cell_1_12_77_1_holds : orientation 1 12 77 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_77_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_77_1 |>.symm
theorem cell_1_12_78_0_holds : orientation 1 12 78 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_78_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_78_0 |>.symm
theorem cell_1_12_78_1_holds : orientation 1 12 78 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_78_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_78_1 |>.symm
theorem cell_1_12_79_0_holds : orientation 1 12 79 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_79_0_test
  · intro _; exact Packed.cap_1_3_79_0 |>.symm
  · intro _; exact Packed.cap_1_4_79_0 |>.symm
  · intro _; exact Packed.cap_1_5_79_0 |>.symm
theorem cell_1_12_79_1_holds : orientation 1 12 79 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_79_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_79_1 |>.symm
  · intro _; exact Packed.cap_1_5_79_1 |>.symm

theorem cell_1_12_80_0_holds : orientation 1 12 80 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_80_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_80_0 |>.symm
theorem cell_1_12_80_1_holds : orientation 1 12 80 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_80_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_80_1 |>.symm
theorem cell_1_12_81_0_holds : orientation 1 12 81 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_81_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_81_0 |>.symm
theorem cell_1_12_81_1_holds : orientation 1 12 81 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_81_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_81_1 |>.symm
theorem cell_1_12_82_0_holds : orientation 1 12 82 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_82_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_82_0 |>.symm
theorem cell_1_12_82_1_holds : orientation 1 12 82 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_82_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_82_1 |>.symm
theorem cell_1_12_83_0_holds : orientation 1 12 83 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_83_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_83_0 |>.symm
theorem cell_1_12_83_1_holds : orientation 1 12 83 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_83_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_83_1 |>.symm
theorem cell_1_12_84_0_holds : orientation 1 12 84 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_84_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_84_0 |>.symm
theorem cell_1_12_84_1_holds : orientation 1 12 84 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_84_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_84_1 |>.symm
theorem cell_1_12_85_0_holds : orientation 1 12 85 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_85_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_85_0 |>.symm
theorem cell_1_12_85_1_holds : orientation 1 12 85 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_85_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_85_1 |>.symm
theorem cell_1_12_86_0_holds : orientation 1 12 86 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_86_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_86_0 |>.symm
theorem cell_1_12_86_1_holds : orientation 1 12 86 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_86_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_86_1 |>.symm
theorem cell_1_12_87_0_holds : orientation 1 12 87 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_87_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_87_0 |>.symm
theorem cell_1_12_87_1_holds : orientation 1 12 87 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_87_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_87_1 |>.symm
theorem cell_1_12_88_0_holds : orientation 1 12 88 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_88_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_88_0 |>.symm
  · intro _; exact Packed.cap_1_5_88_0 |>.symm
theorem cell_1_12_88_1_holds : orientation 1 12 88 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_88_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_88_1 |>.symm
theorem cell_1_12_89_0_holds : orientation 1 12 89 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_89_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_89_0 |>.symm
theorem cell_1_12_89_1_holds : orientation 1 12 89 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_89_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_89_1 |>.symm
theorem cell_1_12_90_0_holds : orientation 1 12 90 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_90_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_90_0 |>.symm
theorem cell_1_12_90_1_holds : orientation 1 12 90 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_90_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_90_1 |>.symm
theorem cell_1_12_91_0_holds : orientation 1 12 91 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_91_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_91_0 |>.symm
theorem cell_1_12_91_1_holds : orientation 1 12 91 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_91_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_91_1 |>.symm
theorem cell_1_12_92_0_holds : orientation 1 12 92 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_92_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_92_0 |>.symm
theorem cell_1_12_92_1_holds : orientation 1 12 92 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_92_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_92_1 |>.symm
theorem cell_1_12_93_0_holds : orientation 1 12 93 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_93_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_93_0 |>.symm
theorem cell_1_12_93_1_holds : orientation 1 12 93 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_93_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_93_1 |>.symm
theorem cell_1_12_94_0_holds : orientation 1 12 94 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_94_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_94_0 |>.symm
theorem cell_1_12_94_1_holds : orientation 1 12 94 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_94_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_94_1 |>.symm
theorem cell_1_12_95_0_holds : orientation 1 12 95 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_95_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_95_0 |>.symm
  · intro _; exact Packed.cap_1_5_95_0 |>.symm
theorem cell_1_12_95_1_holds : orientation 1 12 95 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_95_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_95_1 |>.symm
  · intro _; exact Packed.cap_1_5_95_1 |>.symm

theorem cell_1_12_96_0_holds : orientation 1 12 96 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_96_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_96_0 |>.symm
  · intro _; exact Packed.cap_1_5_96_0 |>.symm
theorem cell_1_12_96_1_holds : orientation 1 12 96 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_96_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_96_1 |>.symm
  · intro _; exact Packed.cap_1_5_96_1 |>.symm
theorem cell_1_12_97_0_holds : orientation 1 12 97 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_97_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_97_0 |>.symm
  · intro _; exact Packed.cap_1_5_97_0 |>.symm
theorem cell_1_12_97_1_holds : orientation 1 12 97 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_97_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_97_1 |>.symm
  · intro _; exact Packed.cap_1_5_97_1 |>.symm
theorem cell_1_12_98_0_holds : orientation 1 12 98 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_98_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_98_0 |>.symm
theorem cell_1_12_98_1_holds : orientation 1 12 98 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_98_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_98_1 |>.symm
theorem cell_1_12_99_0_holds : orientation 1 12 99 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_99_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_99_0 |>.symm
theorem cell_1_12_99_1_holds : orientation 1 12 99 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_99_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_99_1 |>.symm
  · intro _; exact Packed.cap_1_5_99_1 |>.symm
theorem cell_1_12_100_0_holds : orientation 1 12 100 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_100_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_100_0 |>.symm
  · intro _; exact Packed.cap_1_5_100_0 |>.symm
theorem cell_1_12_100_1_holds : orientation 1 12 100 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_100_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_100_1 |>.symm
  · intro _; exact Packed.cap_1_5_100_1 |>.symm
theorem cell_1_12_101_0_holds : orientation 1 12 101 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_101_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_101_0 |>.symm
theorem cell_1_12_101_1_holds : orientation 1 12 101 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_101_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_101_1 |>.symm
theorem cell_1_12_102_0_holds : orientation 1 12 102 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_102_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_102_0 |>.symm
  · intro _; exact Packed.cap_1_5_102_0 |>.symm
theorem cell_1_12_102_1_holds : orientation 1 12 102 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_102_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_102_1 |>.symm
theorem cell_1_12_103_0_holds : orientation 1 12 103 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_103_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_103_0 |>.symm
  · intro _; exact Packed.cap_1_5_103_0 |>.symm
theorem cell_1_12_103_1_holds : orientation 1 12 103 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_103_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_103_1 |>.symm
  · intro _; exact Packed.cap_1_5_103_1 |>.symm
theorem cell_1_12_104_0_holds : orientation 1 12 104 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_104_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_104_0 |>.symm
theorem cell_1_12_104_1_holds : orientation 1 12 104 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_104_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_104_1 |>.symm
theorem cell_1_12_105_0_holds : orientation 1 12 105 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_105_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_105_0 |>.symm
theorem cell_1_12_105_1_holds : orientation 1 12 105 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_105_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_105_1 |>.symm
theorem cell_1_12_106_0_holds : orientation 1 12 106 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_106_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_106_0 |>.symm
theorem cell_1_12_106_1_holds : orientation 1 12 106 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_106_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_106_1 |>.symm
theorem cell_1_12_107_0_holds : orientation 1 12 107 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_107_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_107_0 |>.symm
theorem cell_1_12_107_1_holds : orientation 1 12 107 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_107_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_107_1 |>.symm
theorem cell_1_12_108_0_holds : orientation 1 12 108 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_108_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_108_0 |>.symm
  · intro _; exact Packed.cap_1_5_108_0 |>.symm
theorem cell_1_12_108_1_holds : orientation 1 12 108 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_108_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_108_1 |>.symm
  · intro _; exact Packed.cap_1_5_108_1 |>.symm
theorem cell_1_12_109_0_holds : orientation 1 12 109 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_109_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_109_0 |>.symm
theorem cell_1_12_109_1_holds : orientation 1 12 109 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_109_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_109_1 |>.symm
theorem cell_1_12_110_0_holds : orientation 1 12 110 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_110_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_110_0 |>.symm
theorem cell_1_12_110_1_holds : orientation 1 12 110 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_110_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_110_1 |>.symm
theorem cell_1_12_111_0_holds : orientation 1 12 111 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_111_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_111_0 |>.symm
  · intro _; exact Packed.cap_1_5_111_0 |>.symm
theorem cell_1_12_111_1_holds : orientation 1 12 111 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_111_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_111_1 |>.symm

theorem cell_1_12_112_0_holds : orientation 1 12 112 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_112_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_112_0 |>.symm
  · intro _; exact Packed.cap_1_5_112_0 |>.symm
theorem cell_1_12_112_1_holds : orientation 1 12 112 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_112_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_112_1 |>.symm
  · intro _; exact Packed.cap_1_5_112_1 |>.symm
theorem cell_1_12_113_0_holds : orientation 1 12 113 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_113_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_113_0 |>.symm
  · intro _; exact Packed.cap_1_5_113_0 |>.symm
theorem cell_1_12_113_1_holds : orientation 1 12 113 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_113_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_113_1 |>.symm
  · intro _; exact Packed.cap_1_5_113_1 |>.symm
theorem cell_1_12_114_0_holds : orientation 1 12 114 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_114_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_114_0 |>.symm
  · intro _; exact Packed.cap_1_5_114_0 |>.symm
theorem cell_1_12_114_1_holds : orientation 1 12 114 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_114_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_114_1 |>.symm
theorem cell_1_12_115_0_holds : orientation 1 12 115 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_115_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_115_0 |>.symm
  · intro _; exact Packed.cap_1_5_115_0 |>.symm
theorem cell_1_12_115_1_holds : orientation 1 12 115 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_115_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_115_1 |>.symm
  · intro _; exact Packed.cap_1_5_115_1 |>.symm
theorem cell_1_12_116_0_holds : orientation 1 12 116 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_116_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_116_0 |>.symm
theorem cell_1_12_116_1_holds : orientation 1 12 116 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_116_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_116_1 |>.symm
theorem cell_1_12_117_0_holds : orientation 1 12 117 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_117_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_117_0 |>.symm
theorem cell_1_12_117_1_holds : orientation 1 12 117 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_117_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_117_1 |>.symm
theorem cell_1_12_118_0_holds : orientation 1 12 118 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_118_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_118_0 |>.symm
  · intro _; exact Packed.cap_1_5_118_0 |>.symm
theorem cell_1_12_118_1_holds : orientation 1 12 118 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_118_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_118_1 |>.symm
theorem cell_1_12_119_0_holds : orientation 1 12 119 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_119_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_119_0 |>.symm
  · intro _; exact Packed.cap_1_5_119_0 |>.symm
theorem cell_1_12_119_1_holds : orientation 1 12 119 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_119_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_119_1 |>.symm
  · intro _; exact Packed.cap_1_5_119_1 |>.symm
theorem cell_1_12_120_0_holds : orientation 1 12 120 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_120_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_120_0 |>.symm
  · intro _; exact Packed.cap_1_5_120_0 |>.symm
theorem cell_1_12_120_1_holds : orientation 1 12 120 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_120_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_120_1 |>.symm
  · intro _; exact Packed.cap_1_5_120_1 |>.symm
theorem cell_1_12_121_0_holds : orientation 1 12 121 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_121_0_test
  · intro _; exact Packed.cap_1_3_121_0 |>.symm
  · intro _; exact Packed.cap_1_4_121_0 |>.symm
  · intro _; exact Packed.cap_1_5_121_0 |>.symm
theorem cell_1_12_121_1_holds : orientation 1 12 121 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_121_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_121_1 |>.symm
  · intro _; exact Packed.cap_1_5_121_1 |>.symm
theorem cell_1_12_122_0_holds : orientation 1 12 122 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_122_0_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_122_0 |>.symm
theorem cell_1_12_122_1_holds : orientation 1 12 122 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_122_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_122_1 |>.symm
theorem cell_1_12_123_0_holds : orientation 1 12 123 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_123_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_123_0 |>.symm
  · intro _; exact Packed.cap_1_5_123_0 |>.symm
theorem cell_1_12_123_1_holds : orientation 1 12 123 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_123_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_123_1 |>.symm
theorem cell_1_12_124_0_holds : orientation 1 12 124 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_124_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_124_0 |>.symm
  · intro _; exact Packed.cap_1_5_124_0 |>.symm
theorem cell_1_12_124_1_holds : orientation 1 12 124 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_124_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_124_1 |>.symm
  · intro _; exact Packed.cap_1_5_124_1 |>.symm
theorem cell_1_12_125_0_holds : orientation 1 12 125 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_125_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_125_0 |>.symm
  · intro _; exact Packed.cap_1_5_125_0 |>.symm
theorem cell_1_12_125_1_holds : orientation 1 12 125 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_125_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_125_1 |>.symm
  · intro _; exact Packed.cap_1_5_125_1 |>.symm
theorem cell_1_12_126_0_holds : orientation 1 12 126 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_126_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_126_0 |>.symm
  · intro _; exact Packed.cap_1_5_126_0 |>.symm
theorem cell_1_12_126_1_holds : orientation 1 12 126 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_126_1_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_126_1 |>.symm
  · intro _; exact Packed.cap_1_5_126_1 |>.symm
theorem cell_1_12_127_0_holds : orientation 1 12 127 0 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_127_0_test
  · intro h; change 4≤3 at h; omega
  · intro _; exact Packed.cap_1_4_127_0 |>.symm
  · intro _; exact Packed.cap_1_5_127_0 |>.symm
theorem cell_1_12_127_1_holds : orientation 1 12 127 1 := by
  apply of_tested _ _ _ _ _ _ cell_1_12_127_1_test
  · intro h; change 5≤3 at h; omega
  · intro h; change 5≤4 at h; omega
  · intro _; exact Packed.cap_1_5_127_1 |>.symm

end WangEight.Odd.FloorCheck

namespace WangEight.Odd
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem digits_1_12 : fixedDigitsChecks 1 12 := by
  intro p z
  fin_cases p <;> fin_cases z
  · exact FloorCheck.cell_1_12_0_0_holds
  · exact FloorCheck.cell_1_12_0_1_holds
  · exact FloorCheck.cell_1_12_1_0_holds
  · exact FloorCheck.cell_1_12_1_1_holds
  · exact FloorCheck.cell_1_12_2_0_holds
  · exact FloorCheck.cell_1_12_2_1_holds
  · exact FloorCheck.cell_1_12_3_0_holds
  · exact FloorCheck.cell_1_12_3_1_holds
  · exact FloorCheck.cell_1_12_4_0_holds
  · exact FloorCheck.cell_1_12_4_1_holds
  · exact FloorCheck.cell_1_12_5_0_holds
  · exact FloorCheck.cell_1_12_5_1_holds
  · exact FloorCheck.cell_1_12_6_0_holds
  · exact FloorCheck.cell_1_12_6_1_holds
  · exact FloorCheck.cell_1_12_7_0_holds
  · exact FloorCheck.cell_1_12_7_1_holds
  · exact FloorCheck.cell_1_12_8_0_holds
  · exact FloorCheck.cell_1_12_8_1_holds
  · exact FloorCheck.cell_1_12_9_0_holds
  · exact FloorCheck.cell_1_12_9_1_holds
  · exact FloorCheck.cell_1_12_10_0_holds
  · exact FloorCheck.cell_1_12_10_1_holds
  · exact FloorCheck.cell_1_12_11_0_holds
  · exact FloorCheck.cell_1_12_11_1_holds
  · exact FloorCheck.cell_1_12_12_0_holds
  · exact FloorCheck.cell_1_12_12_1_holds
  · exact FloorCheck.cell_1_12_13_0_holds
  · exact FloorCheck.cell_1_12_13_1_holds
  · exact FloorCheck.cell_1_12_14_0_holds
  · exact FloorCheck.cell_1_12_14_1_holds
  · exact FloorCheck.cell_1_12_15_0_holds
  · exact FloorCheck.cell_1_12_15_1_holds
  · exact FloorCheck.cell_1_12_16_0_holds
  · exact FloorCheck.cell_1_12_16_1_holds
  · exact FloorCheck.cell_1_12_17_0_holds
  · exact FloorCheck.cell_1_12_17_1_holds
  · exact FloorCheck.cell_1_12_18_0_holds
  · exact FloorCheck.cell_1_12_18_1_holds
  · exact FloorCheck.cell_1_12_19_0_holds
  · exact FloorCheck.cell_1_12_19_1_holds
  · exact FloorCheck.cell_1_12_20_0_holds
  · exact FloorCheck.cell_1_12_20_1_holds
  · exact FloorCheck.cell_1_12_21_0_holds
  · exact FloorCheck.cell_1_12_21_1_holds
  · exact FloorCheck.cell_1_12_22_0_holds
  · exact FloorCheck.cell_1_12_22_1_holds
  · exact FloorCheck.cell_1_12_23_0_holds
  · exact FloorCheck.cell_1_12_23_1_holds
  · exact FloorCheck.cell_1_12_24_0_holds
  · exact FloorCheck.cell_1_12_24_1_holds
  · exact FloorCheck.cell_1_12_25_0_holds
  · exact FloorCheck.cell_1_12_25_1_holds
  · exact FloorCheck.cell_1_12_26_0_holds
  · exact FloorCheck.cell_1_12_26_1_holds
  · exact FloorCheck.cell_1_12_27_0_holds
  · exact FloorCheck.cell_1_12_27_1_holds
  · exact FloorCheck.cell_1_12_28_0_holds
  · exact FloorCheck.cell_1_12_28_1_holds
  · exact FloorCheck.cell_1_12_29_0_holds
  · exact FloorCheck.cell_1_12_29_1_holds
  · exact FloorCheck.cell_1_12_30_0_holds
  · exact FloorCheck.cell_1_12_30_1_holds
  · exact FloorCheck.cell_1_12_31_0_holds
  · exact FloorCheck.cell_1_12_31_1_holds
  · exact FloorCheck.cell_1_12_32_0_holds
  · exact FloorCheck.cell_1_12_32_1_holds
  · exact FloorCheck.cell_1_12_33_0_holds
  · exact FloorCheck.cell_1_12_33_1_holds
  · exact FloorCheck.cell_1_12_34_0_holds
  · exact FloorCheck.cell_1_12_34_1_holds
  · exact FloorCheck.cell_1_12_35_0_holds
  · exact FloorCheck.cell_1_12_35_1_holds
  · exact FloorCheck.cell_1_12_36_0_holds
  · exact FloorCheck.cell_1_12_36_1_holds
  · exact FloorCheck.cell_1_12_37_0_holds
  · exact FloorCheck.cell_1_12_37_1_holds
  · exact FloorCheck.cell_1_12_38_0_holds
  · exact FloorCheck.cell_1_12_38_1_holds
  · exact FloorCheck.cell_1_12_39_0_holds
  · exact FloorCheck.cell_1_12_39_1_holds
  · exact FloorCheck.cell_1_12_40_0_holds
  · exact FloorCheck.cell_1_12_40_1_holds
  · exact FloorCheck.cell_1_12_41_0_holds
  · exact FloorCheck.cell_1_12_41_1_holds
  · exact FloorCheck.cell_1_12_42_0_holds
  · exact FloorCheck.cell_1_12_42_1_holds
  · exact FloorCheck.cell_1_12_43_0_holds
  · exact FloorCheck.cell_1_12_43_1_holds
  · exact FloorCheck.cell_1_12_44_0_holds
  · exact FloorCheck.cell_1_12_44_1_holds
  · exact FloorCheck.cell_1_12_45_0_holds
  · exact FloorCheck.cell_1_12_45_1_holds
  · exact FloorCheck.cell_1_12_46_0_holds
  · exact FloorCheck.cell_1_12_46_1_holds
  · exact FloorCheck.cell_1_12_47_0_holds
  · exact FloorCheck.cell_1_12_47_1_holds
  · exact FloorCheck.cell_1_12_48_0_holds
  · exact FloorCheck.cell_1_12_48_1_holds
  · exact FloorCheck.cell_1_12_49_0_holds
  · exact FloorCheck.cell_1_12_49_1_holds
  · exact FloorCheck.cell_1_12_50_0_holds
  · exact FloorCheck.cell_1_12_50_1_holds
  · exact FloorCheck.cell_1_12_51_0_holds
  · exact FloorCheck.cell_1_12_51_1_holds
  · exact FloorCheck.cell_1_12_52_0_holds
  · exact FloorCheck.cell_1_12_52_1_holds
  · exact FloorCheck.cell_1_12_53_0_holds
  · exact FloorCheck.cell_1_12_53_1_holds
  · exact FloorCheck.cell_1_12_54_0_holds
  · exact FloorCheck.cell_1_12_54_1_holds
  · exact FloorCheck.cell_1_12_55_0_holds
  · exact FloorCheck.cell_1_12_55_1_holds
  · exact FloorCheck.cell_1_12_56_0_holds
  · exact FloorCheck.cell_1_12_56_1_holds
  · exact FloorCheck.cell_1_12_57_0_holds
  · exact FloorCheck.cell_1_12_57_1_holds
  · exact FloorCheck.cell_1_12_58_0_holds
  · exact FloorCheck.cell_1_12_58_1_holds
  · exact FloorCheck.cell_1_12_59_0_holds
  · exact FloorCheck.cell_1_12_59_1_holds
  · exact FloorCheck.cell_1_12_60_0_holds
  · exact FloorCheck.cell_1_12_60_1_holds
  · exact FloorCheck.cell_1_12_61_0_holds
  · exact FloorCheck.cell_1_12_61_1_holds
  · exact FloorCheck.cell_1_12_62_0_holds
  · exact FloorCheck.cell_1_12_62_1_holds
  · exact FloorCheck.cell_1_12_63_0_holds
  · exact FloorCheck.cell_1_12_63_1_holds
  · exact FloorCheck.cell_1_12_64_0_holds
  · exact FloorCheck.cell_1_12_64_1_holds
  · exact FloorCheck.cell_1_12_65_0_holds
  · exact FloorCheck.cell_1_12_65_1_holds
  · exact FloorCheck.cell_1_12_66_0_holds
  · exact FloorCheck.cell_1_12_66_1_holds
  · exact FloorCheck.cell_1_12_67_0_holds
  · exact FloorCheck.cell_1_12_67_1_holds
  · exact FloorCheck.cell_1_12_68_0_holds
  · exact FloorCheck.cell_1_12_68_1_holds
  · exact FloorCheck.cell_1_12_69_0_holds
  · exact FloorCheck.cell_1_12_69_1_holds
  · exact FloorCheck.cell_1_12_70_0_holds
  · exact FloorCheck.cell_1_12_70_1_holds
  · exact FloorCheck.cell_1_12_71_0_holds
  · exact FloorCheck.cell_1_12_71_1_holds
  · exact FloorCheck.cell_1_12_72_0_holds
  · exact FloorCheck.cell_1_12_72_1_holds
  · exact FloorCheck.cell_1_12_73_0_holds
  · exact FloorCheck.cell_1_12_73_1_holds
  · exact FloorCheck.cell_1_12_74_0_holds
  · exact FloorCheck.cell_1_12_74_1_holds
  · exact FloorCheck.cell_1_12_75_0_holds
  · exact FloorCheck.cell_1_12_75_1_holds
  · exact FloorCheck.cell_1_12_76_0_holds
  · exact FloorCheck.cell_1_12_76_1_holds
  · exact FloorCheck.cell_1_12_77_0_holds
  · exact FloorCheck.cell_1_12_77_1_holds
  · exact FloorCheck.cell_1_12_78_0_holds
  · exact FloorCheck.cell_1_12_78_1_holds
  · exact FloorCheck.cell_1_12_79_0_holds
  · exact FloorCheck.cell_1_12_79_1_holds
  · exact FloorCheck.cell_1_12_80_0_holds
  · exact FloorCheck.cell_1_12_80_1_holds
  · exact FloorCheck.cell_1_12_81_0_holds
  · exact FloorCheck.cell_1_12_81_1_holds
  · exact FloorCheck.cell_1_12_82_0_holds
  · exact FloorCheck.cell_1_12_82_1_holds
  · exact FloorCheck.cell_1_12_83_0_holds
  · exact FloorCheck.cell_1_12_83_1_holds
  · exact FloorCheck.cell_1_12_84_0_holds
  · exact FloorCheck.cell_1_12_84_1_holds
  · exact FloorCheck.cell_1_12_85_0_holds
  · exact FloorCheck.cell_1_12_85_1_holds
  · exact FloorCheck.cell_1_12_86_0_holds
  · exact FloorCheck.cell_1_12_86_1_holds
  · exact FloorCheck.cell_1_12_87_0_holds
  · exact FloorCheck.cell_1_12_87_1_holds
  · exact FloorCheck.cell_1_12_88_0_holds
  · exact FloorCheck.cell_1_12_88_1_holds
  · exact FloorCheck.cell_1_12_89_0_holds
  · exact FloorCheck.cell_1_12_89_1_holds
  · exact FloorCheck.cell_1_12_90_0_holds
  · exact FloorCheck.cell_1_12_90_1_holds
  · exact FloorCheck.cell_1_12_91_0_holds
  · exact FloorCheck.cell_1_12_91_1_holds
  · exact FloorCheck.cell_1_12_92_0_holds
  · exact FloorCheck.cell_1_12_92_1_holds
  · exact FloorCheck.cell_1_12_93_0_holds
  · exact FloorCheck.cell_1_12_93_1_holds
  · exact FloorCheck.cell_1_12_94_0_holds
  · exact FloorCheck.cell_1_12_94_1_holds
  · exact FloorCheck.cell_1_12_95_0_holds
  · exact FloorCheck.cell_1_12_95_1_holds
  · exact FloorCheck.cell_1_12_96_0_holds
  · exact FloorCheck.cell_1_12_96_1_holds
  · exact FloorCheck.cell_1_12_97_0_holds
  · exact FloorCheck.cell_1_12_97_1_holds
  · exact FloorCheck.cell_1_12_98_0_holds
  · exact FloorCheck.cell_1_12_98_1_holds
  · exact FloorCheck.cell_1_12_99_0_holds
  · exact FloorCheck.cell_1_12_99_1_holds
  · exact FloorCheck.cell_1_12_100_0_holds
  · exact FloorCheck.cell_1_12_100_1_holds
  · exact FloorCheck.cell_1_12_101_0_holds
  · exact FloorCheck.cell_1_12_101_1_holds
  · exact FloorCheck.cell_1_12_102_0_holds
  · exact FloorCheck.cell_1_12_102_1_holds
  · exact FloorCheck.cell_1_12_103_0_holds
  · exact FloorCheck.cell_1_12_103_1_holds
  · exact FloorCheck.cell_1_12_104_0_holds
  · exact FloorCheck.cell_1_12_104_1_holds
  · exact FloorCheck.cell_1_12_105_0_holds
  · exact FloorCheck.cell_1_12_105_1_holds
  · exact FloorCheck.cell_1_12_106_0_holds
  · exact FloorCheck.cell_1_12_106_1_holds
  · exact FloorCheck.cell_1_12_107_0_holds
  · exact FloorCheck.cell_1_12_107_1_holds
  · exact FloorCheck.cell_1_12_108_0_holds
  · exact FloorCheck.cell_1_12_108_1_holds
  · exact FloorCheck.cell_1_12_109_0_holds
  · exact FloorCheck.cell_1_12_109_1_holds
  · exact FloorCheck.cell_1_12_110_0_holds
  · exact FloorCheck.cell_1_12_110_1_holds
  · exact FloorCheck.cell_1_12_111_0_holds
  · exact FloorCheck.cell_1_12_111_1_holds
  · exact FloorCheck.cell_1_12_112_0_holds
  · exact FloorCheck.cell_1_12_112_1_holds
  · exact FloorCheck.cell_1_12_113_0_holds
  · exact FloorCheck.cell_1_12_113_1_holds
  · exact FloorCheck.cell_1_12_114_0_holds
  · exact FloorCheck.cell_1_12_114_1_holds
  · exact FloorCheck.cell_1_12_115_0_holds
  · exact FloorCheck.cell_1_12_115_1_holds
  · exact FloorCheck.cell_1_12_116_0_holds
  · exact FloorCheck.cell_1_12_116_1_holds
  · exact FloorCheck.cell_1_12_117_0_holds
  · exact FloorCheck.cell_1_12_117_1_holds
  · exact FloorCheck.cell_1_12_118_0_holds
  · exact FloorCheck.cell_1_12_118_1_holds
  · exact FloorCheck.cell_1_12_119_0_holds
  · exact FloorCheck.cell_1_12_119_1_holds
  · exact FloorCheck.cell_1_12_120_0_holds
  · exact FloorCheck.cell_1_12_120_1_holds
  · exact FloorCheck.cell_1_12_121_0_holds
  · exact FloorCheck.cell_1_12_121_1_holds
  · exact FloorCheck.cell_1_12_122_0_holds
  · exact FloorCheck.cell_1_12_122_1_holds
  · exact FloorCheck.cell_1_12_123_0_holds
  · exact FloorCheck.cell_1_12_123_1_holds
  · exact FloorCheck.cell_1_12_124_0_holds
  · exact FloorCheck.cell_1_12_124_1_holds
  · exact FloorCheck.cell_1_12_125_0_holds
  · exact FloorCheck.cell_1_12_125_1_holds
  · exact FloorCheck.cell_1_12_126_0_holds
  · exact FloorCheck.cell_1_12_126_1_holds
  · exact FloorCheck.cell_1_12_127_0_holds
  · exact FloorCheck.cell_1_12_127_1_holds

end WangEight.Odd
