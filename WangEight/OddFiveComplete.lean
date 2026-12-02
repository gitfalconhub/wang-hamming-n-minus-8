import WangEight.OddFiveCapsExactAll
import WangEight.OddFivePacked
import WangEight.OddCapProof2
import WangEight.OddCompleteLarge

namespace WangEight.Odd.Five
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem row_0_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 0) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_0_0 fourth_0_0 (by intro k; unfold Packed.digits; omega)
  · exact test_0_0
  · right; exact fifth_0_0_exact
  · left; rfl

theorem row_0_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 0) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_0_1 fourth_0_1 (by intro k; unfold Packed.digits; omega)
  · exact test_0_1
  · right; exact fifth_0_1_exact
  · right; exact fourth_0_1_exact

theorem row_1_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 1) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_1_0 fourth_1_0 (by intro k; unfold Packed.digits; omega)
  · exact test_1_0
  · right; exact fifth_1_0_exact
  · left; rfl

theorem row_1_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 1) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_1_1 fourth_1_1 (by intro k; unfold Packed.digits; omega)
  · exact test_1_1
  · right; exact fifth_1_1_exact
  · left; rfl

theorem row_2_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 2) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_2_0 fourth_2_0 (by intro k; unfold Packed.digits; omega)
  · exact test_2_0
  · right; exact fifth_2_0_exact
  · left; rfl

theorem row_2_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 2) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_2_1 fourth_2_1 (by intro k; unfold Packed.digits; omega)
  · exact test_2_1
  · right; exact fifth_2_1_exact
  · left; rfl

theorem row_3_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 3) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_3_0 fourth_3_0 (by intro k; unfold Packed.digits; omega)
  · exact test_3_0
  · right; exact fifth_3_0_exact
  · left; rfl

theorem row_3_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 3) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_3_1 fourth_3_1 (by intro k; unfold Packed.digits; omega)
  · exact test_3_1
  · right; exact fifth_3_1_exact
  · left; rfl

theorem row_4_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 4) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_4_0 fourth_4_0 (by intro k; unfold Packed.digits; omega)
  · exact test_4_0
  · right; exact fifth_4_0_exact
  · left; rfl

theorem row_4_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 4) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_4_1 fourth_4_1 (by intro k; unfold Packed.digits; omega)
  · exact test_4_1
  · right; exact fifth_4_1_exact
  · left; rfl

theorem row_5_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 5) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_5_0 fourth_5_0 (by intro k; unfold Packed.digits; omega)
  · exact test_5_0
  · right; exact fifth_5_0_exact
  · left; rfl

theorem row_5_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 5) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_5_1 fourth_5_1 (by intro k; unfold Packed.digits; omega)
  · exact test_5_1
  · right; exact fifth_5_1_exact
  · left; rfl

theorem row_6_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 6) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_6_0 fourth_6_0 (by intro k; unfold Packed.digits; omega)
  · exact test_6_0
  · right; exact fifth_6_0_exact
  · left; rfl

theorem row_6_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 6) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_6_1 fourth_6_1 (by intro k; unfold Packed.digits; omega)
  · exact test_6_1
  · right; exact fifth_6_1_exact
  · left; rfl

theorem row_7_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 7) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_7_0 fourth_7_0 (by intro k; unfold Packed.digits; omega)
  · exact test_7_0
  · right; exact fifth_7_0_exact
  · left; rfl

theorem row_7_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 7) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_7_1 fourth_7_1 (by intro k; unfold Packed.digits; omega)
  · exact test_7_1
  · right; exact fifth_7_1_exact
  · left; rfl

theorem row_8_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 8) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_8_0 fourth_8_0 (by intro k; unfold Packed.digits; omega)
  · exact test_8_0
  · right; exact fifth_8_0_exact
  · right; exact fourth_8_0_exact

theorem row_8_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 8) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_8_1 fourth_8_1 (by intro k; unfold Packed.digits; omega)
  · exact test_8_1
  · right; exact fifth_8_1_exact
  · left; rfl

theorem row_9_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 9) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_9_0 fourth_9_0 (by intro k; unfold Packed.digits; omega)
  · exact test_9_0
  · right; exact fifth_9_0_exact
  · left; rfl

theorem row_9_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 9) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_9_1 fourth_9_1 (by intro k; unfold Packed.digits; omega)
  · exact test_9_1
  · right; exact fifth_9_1_exact
  · left; rfl

theorem row_10_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 10) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_10_0 fourth_10_0 (by intro k; unfold Packed.digits; omega)
  · exact test_10_0
  · right; exact fifth_10_0_exact
  · left; rfl

theorem row_10_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 10) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_10_1 fourth_10_1 (by intro k; unfold Packed.digits; omega)
  · exact test_10_1
  · right; exact fifth_10_1_exact
  · left; rfl

theorem row_11_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 11) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_11_0 fourth_11_0 (by intro k; unfold Packed.digits; omega)
  · exact test_11_0
  · right; exact fifth_11_0_exact
  · left; rfl

theorem row_11_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 11) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_11_1 fourth_11_1 (by intro k; unfold Packed.digits; omega)
  · exact test_11_1
  · right; exact fifth_11_1_exact
  · left; rfl

theorem row_12_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 12) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_12_0 fourth_12_0 (by intro k; unfold Packed.digits; omega)
  · exact test_12_0
  · right; exact fifth_12_0_exact
  · left; rfl

theorem row_12_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 12) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_12_1 fourth_12_1 (by intro k; unfold Packed.digits; omega)
  · exact test_12_1
  · right; exact fifth_12_1_exact
  · left; rfl

theorem row_13_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 13) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_13_0 fourth_13_0 (by intro k; unfold Packed.digits; omega)
  · exact test_13_0
  · right; exact fifth_13_0_exact
  · left; rfl

theorem row_13_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 13) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_13_1 fourth_13_1 (by intro k; unfold Packed.digits; omega)
  · exact test_13_1
  · right; exact fifth_13_1_exact
  · left; rfl

theorem row_14_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 14) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_14_0 fourth_14_0 (by intro k; unfold Packed.digits; omega)
  · exact test_14_0
  · right; exact fifth_14_0_exact
  · left; rfl

theorem row_14_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 14) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_14_1 fourth_14_1 (by intro k; unfold Packed.digits; omega)
  · exact test_14_1
  · right; exact fifth_14_1_exact
  · left; rfl

theorem row_15_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 15) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_15_0 fourth_15_0 (by intro k; unfold Packed.digits; omega)
  · exact test_15_0
  · right; exact fifth_15_0_exact
  · left; rfl

theorem row_15_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 15) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_15_1 fourth_15_1 (by intro k; unfold Packed.digits; omega)
  · exact test_15_1
  · right; exact fifth_15_1_exact
  · left; rfl

theorem row_16_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 16) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_16_0 fourth_16_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_16_0
  · right; exact fifth_16_0_exact
  · left; rfl

theorem row_16_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 16) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_16_1 fourth_16_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_16_1
  · right; exact fifth_16_1_exact
  · left; rfl

theorem row_17_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 17) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_17_0 fourth_17_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_17_0
  · right; exact fifth_17_0_exact
  · left; rfl

theorem row_17_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 17) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_17_1 fourth_17_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_17_1
  · right; exact fifth_17_1_exact
  · left; rfl

theorem row_18_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 18) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_18_0 fourth_18_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_18_0
  · right; exact fifth_18_0_exact
  · left; rfl

theorem row_18_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 18) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_18_1 fourth_18_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_18_1
  · right; exact fifth_18_1_exact
  · left; rfl

theorem row_19_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 19) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_19_0 fourth_19_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_19_0
  · right; exact fifth_19_0_exact
  · left; rfl

theorem row_19_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 19) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_19_1 fourth_19_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_19_1
  · right; exact fifth_19_1_exact
  · left; rfl

theorem row_20_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 20) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_20_0 fourth_20_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_20_0
  · right; exact fifth_20_0_exact
  · left; rfl

theorem row_20_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 20) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_20_1 fourth_20_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_20_1
  · right; exact fifth_20_1_exact
  · left; rfl

theorem row_21_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 21) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_21_0 fourth_21_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_21_0
  · right; exact fifth_21_0_exact
  · left; rfl

theorem row_21_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 21) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_21_1 fourth_21_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_21_1
  · right; exact fifth_21_1_exact
  · left; rfl

theorem row_22_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 22) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_22_0 fourth_22_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_22_0
  · right; exact fifth_22_0_exact
  · left; rfl

theorem row_22_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 22) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_22_1 fourth_22_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_22_1
  · right; exact fifth_22_1_exact
  · left; rfl

theorem row_23_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 23) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_23_0 fourth_23_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_23_0
  · right; exact fifth_23_0_exact
  · left; rfl

theorem row_23_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 23) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_23_1 fourth_23_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_23_1
  · right; exact fifth_23_1_exact
  · left; rfl

theorem row_24_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 24) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_24_0 fourth_24_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_24_0
  · right; exact fifth_24_0_exact
  · left; rfl

theorem row_24_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 24) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_24_1 fourth_24_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_24_1
  · right; exact fifth_24_1_exact
  · left; rfl

theorem row_25_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 25) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_25_0 fourth_25_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_25_0
  · right; exact fifth_25_0_exact
  · left; rfl

theorem row_25_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 25) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_25_1 fourth_25_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_25_1
  · right; exact fifth_25_1_exact
  · left; rfl

theorem row_26_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 26) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_26_0 fourth_26_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_26_0
  · right; exact fifth_26_0_exact
  · left; rfl

theorem row_26_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 26) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_26_1 fourth_26_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_26_1
  · right; exact fifth_26_1_exact
  · left; rfl

theorem row_27_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 27) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_27_0 fourth_27_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_27_0
  · right; exact fifth_27_0_exact
  · left; rfl

theorem row_27_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 27) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_27_1 fourth_27_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_27_1
  · right; exact fifth_27_1_exact
  · left; rfl

theorem row_28_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 28) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_28_0 fourth_28_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_28_0
  · right; exact fifth_28_0_exact
  · left; rfl

theorem row_28_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 28) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_28_1 fourth_28_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_28_1
  · right; exact fifth_28_1_exact
  · left; rfl

theorem row_29_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 29) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_29_0 fourth_29_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_29_0
  · right; exact fifth_29_0_exact
  · left; rfl

theorem row_29_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 29) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_29_1 fourth_29_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_29_1
  · right; exact fifth_29_1_exact
  · left; rfl

theorem row_30_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 30) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_30_0 fourth_30_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_30_0
  · right; exact fifth_30_0_exact
  · left; rfl

theorem row_30_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 30) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_30_1 fourth_30_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_30_1
  · right; exact fifth_30_1_exact
  · left; rfl

theorem row_31_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 31) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_31_0 fourth_31_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_31_0
  · right; exact fifth_31_0_exact
  · left; rfl

theorem row_31_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 31) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_31_1 fourth_31_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_31_1
  · right; exact fifth_31_1_exact
  · left; rfl

theorem row_32_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 32) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_32_0 fourth_32_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_32_0
  · right; exact fifth_32_0_exact
  · left; rfl

theorem row_32_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 32) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_32_1 fourth_32_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_32_1
  · right; exact fifth_32_1_exact
  · left; rfl

theorem row_33_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 33) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_33_0 fourth_33_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_33_0
  · right; exact fifth_33_0_exact
  · left; rfl

theorem row_33_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 33) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_33_1 fourth_33_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_33_1
  · right; exact fifth_33_1_exact
  · left; rfl

theorem row_34_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 34) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_34_0 fourth_34_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_34_0
  · right; exact fifth_34_0_exact
  · left; rfl

theorem row_34_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 34) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_34_1 fourth_34_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_34_1
  · right; exact fifth_34_1_exact
  · left; rfl

theorem row_35_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 35) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_35_0 fourth_35_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_35_0
  · right; exact fifth_35_0_exact
  · left; rfl

theorem row_35_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 35) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_35_1 fourth_35_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_35_1
  · right; exact fifth_35_1_exact
  · left; rfl

theorem row_36_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 36) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_36_0 fourth_36_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_36_0
  · right; exact fifth_36_0_exact
  · left; rfl

theorem row_36_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 36) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_36_1 fourth_36_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_36_1
  · right; exact fifth_36_1_exact
  · left; rfl

theorem row_37_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 37) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_37_0 fourth_37_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_37_0
  · right; exact fifth_37_0_exact
  · left; rfl

theorem row_37_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 37) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_37_1 fourth_37_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_37_1
  · right; exact fifth_37_1_exact
  · left; rfl

theorem row_38_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 38) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_38_0 fourth_38_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_38_0
  · right; exact fifth_38_0_exact
  · left; rfl

theorem row_38_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 38) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_38_1 fourth_38_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_38_1
  · right; exact fifth_38_1_exact
  · left; rfl

theorem row_39_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 39) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_39_0 fourth_39_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_39_0
  · right; exact fifth_39_0_exact
  · left; rfl

theorem row_39_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 39) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_39_1 fourth_39_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_39_1
  · right; exact fifth_39_1_exact
  · left; rfl

theorem row_40_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 40) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_40_0 fourth_40_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_40_0
  · right; exact fifth_40_0_exact
  · left; rfl

theorem row_40_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 40) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_40_1 fourth_40_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_40_1
  · right; exact fifth_40_1_exact
  · left; rfl

theorem row_41_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 41) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_41_0 fourth_41_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_41_0
  · right; exact fifth_41_0_exact
  · left; rfl

theorem row_41_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 41) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_41_1 fourth_41_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_41_1
  · right; exact fifth_41_1_exact
  · left; rfl

theorem row_42_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 42) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_42_0 fourth_42_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_42_0
  · left; rfl
  · left; rfl

theorem row_42_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 42) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_42_1 fourth_42_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_42_1
  · left; rfl
  · left; rfl

theorem row_43_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 43) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_43_0 fourth_43_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_43_0
  · right; exact fifth_43_0_exact
  · left; rfl

theorem row_43_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 43) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_43_1 fourth_43_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_43_1
  · right; exact fifth_43_1_exact
  · left; rfl

theorem row_44_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 44) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_44_0 fourth_44_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_44_0
  · right; exact fifth_44_0_exact
  · left; rfl

theorem row_44_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 44) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_44_1 fourth_44_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_44_1
  · right; exact fifth_44_1_exact
  · left; rfl

theorem row_45_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 45) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_45_0 fourth_45_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_45_0
  · right; exact fifth_45_0_exact
  · left; rfl

theorem row_45_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 45) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_45_1 fourth_45_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_45_1
  · right; exact fifth_45_1_exact
  · left; rfl

theorem row_46_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 46) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_46_0 fourth_46_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_46_0
  · right; exact fifth_46_0_exact
  · left; rfl

theorem row_46_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 46) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_46_1 fourth_46_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_46_1
  · right; exact fifth_46_1_exact
  · left; rfl

theorem row_47_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 47) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_47_0 fourth_47_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_47_0
  · right; exact fifth_47_0_exact
  · left; rfl

theorem row_47_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 47) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_47_1 fourth_47_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_47_1
  · right; exact fifth_47_1_exact
  · left; rfl

theorem row_48_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 48) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_48_0 fourth_48_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_48_0
  · right; exact fifth_48_0_exact
  · left; rfl

theorem row_48_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 48) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_48_1 fourth_48_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_48_1
  · right; exact fifth_48_1_exact
  · left; rfl

theorem row_49_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 49) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_49_0 fourth_49_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_49_0
  · right; exact fifth_49_0_exact
  · left; rfl

theorem row_49_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 49) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_49_1 fourth_49_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_49_1
  · right; exact fifth_49_1_exact
  · left; rfl

theorem row_50_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 50) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_50_0 fourth_50_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_50_0
  · right; exact fifth_50_0_exact
  · left; rfl

theorem row_50_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 50) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_50_1 fourth_50_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_50_1
  · right; exact fifth_50_1_exact
  · left; rfl

theorem row_51_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 51) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_51_0 fourth_51_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_51_0
  · right; exact fifth_51_0_exact
  · left; rfl

theorem row_51_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 51) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_51_1 fourth_51_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_51_1
  · right; exact fifth_51_1_exact
  · left; rfl

theorem row_52_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 52) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_52_0 fourth_52_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_52_0
  · right; exact fifth_52_0_exact
  · left; rfl

theorem row_52_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 52) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_52_1 fourth_52_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_52_1
  · right; exact fifth_52_1_exact
  · left; rfl

theorem row_53_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 53) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_53_0 fourth_53_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_53_0
  · right; exact fifth_53_0_exact
  · left; rfl

theorem row_53_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 53) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_53_1 fourth_53_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_53_1
  · right; exact fifth_53_1_exact
  · left; rfl

theorem row_54_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 54) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_54_0 fourth_54_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_54_0
  · right; exact fifth_54_0_exact
  · left; rfl

theorem row_54_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 54) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_54_1 fourth_54_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_54_1
  · right; exact fifth_54_1_exact
  · left; rfl

theorem row_55_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 55) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_55_0 fourth_55_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_55_0
  · right; exact fifth_55_0_exact
  · left; rfl

theorem row_55_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 55) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_55_1 fourth_55_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_55_1
  · right; exact fifth_55_1_exact
  · left; rfl

theorem row_56_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 56) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_56_0 fourth_56_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_56_0
  · right; exact fifth_56_0_exact
  · left; rfl

theorem row_56_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 56) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_56_1 fourth_56_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_56_1
  · right; exact fifth_56_1_exact
  · left; rfl

theorem row_57_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 57) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_57_0 fourth_57_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_57_0
  · right; exact fifth_57_0_exact
  · left; rfl

theorem row_57_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 57) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_57_1 fourth_57_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_57_1
  · right; exact fifth_57_1_exact
  · left; rfl

theorem row_58_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 58) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_58_0 fourth_58_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_58_0
  · right; exact fifth_58_0_exact
  · left; rfl

theorem row_58_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 58) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_58_1 fourth_58_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_58_1
  · right; exact fifth_58_1_exact
  · left; rfl

theorem row_59_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 59) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_59_0 fourth_59_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_59_0
  · right; exact fifth_59_0_exact
  · left; rfl

theorem row_59_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 59) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_59_1 fourth_59_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_59_1
  · right; exact fifth_59_1_exact
  · left; rfl

theorem row_60_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 60) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_60_0 fourth_60_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_60_0
  · right; exact fifth_60_0_exact
  · left; rfl

theorem row_60_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 60) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_60_1 fourth_60_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_60_1
  · right; exact fifth_60_1_exact
  · left; rfl

theorem row_61_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 61) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_61_0 fourth_61_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_61_0
  · right; exact fifth_61_0_exact
  · left; rfl

theorem row_61_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 61) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_61_1 fourth_61_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_61_1
  · right; exact fifth_61_1_exact
  · left; rfl

theorem row_62_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 62) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_62_0 fourth_62_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_62_0
  · right; exact fifth_62_0_exact
  · left; rfl

theorem row_62_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 62) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_62_1 fourth_62_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_62_1
  · right; exact fifth_62_1_exact
  · left; rfl

theorem row_63_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 63) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_63_0 fourth_63_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_63_0
  · right; exact fifth_63_0_exact
  · left; rfl

theorem row_63_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 63) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_63_1 fourth_63_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_63_1
  · right; exact fifth_63_1_exact
  · left; rfl

theorem row_64_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 64) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_64_0 fourth_64_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_64_0
  · right; exact fifth_64_0_exact
  · left; rfl

theorem row_64_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 64) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_64_1 fourth_64_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_64_1
  · right; exact fifth_64_1_exact
  · left; rfl

theorem row_65_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 65) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_65_0 fourth_65_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_65_0
  · right; exact fifth_65_0_exact
  · left; rfl

theorem row_65_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 65) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_65_1 fourth_65_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_65_1
  · right; exact fifth_65_1_exact
  · left; rfl

theorem row_66_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 66) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_66_0 fourth_66_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_66_0
  · right; exact fifth_66_0_exact
  · left; rfl

theorem row_66_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 66) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_66_1 fourth_66_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_66_1
  · right; exact fifth_66_1_exact
  · left; rfl

theorem row_67_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 67) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_67_0 fourth_67_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_67_0
  · right; exact fifth_67_0_exact
  · left; rfl

theorem row_67_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 67) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_67_1 fourth_67_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_67_1
  · right; exact fifth_67_1_exact
  · left; rfl

theorem row_68_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 68) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_68_0 fourth_68_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_68_0
  · right; exact fifth_68_0_exact
  · left; rfl

theorem row_68_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 68) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_68_1 fourth_68_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_68_1
  · right; exact fifth_68_1_exact
  · left; rfl

theorem row_69_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 69) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_69_0 fourth_69_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_69_0
  · right; exact fifth_69_0_exact
  · left; rfl

theorem row_69_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 69) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_69_1 fourth_69_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_69_1
  · right; exact fifth_69_1_exact
  · left; rfl

theorem row_70_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 70) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_70_0 fourth_70_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_70_0
  · right; exact fifth_70_0_exact
  · left; rfl

theorem row_70_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 70) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_70_1 fourth_70_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_70_1
  · right; exact fifth_70_1_exact
  · left; rfl

theorem row_71_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 71) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_71_0 fourth_71_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_71_0
  · right; exact fifth_71_0_exact
  · left; rfl

theorem row_71_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 71) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_71_1 fourth_71_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_71_1
  · right; exact fifth_71_1_exact
  · left; rfl

theorem row_72_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 72) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_72_0 fourth_72_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_72_0
  · right; exact fifth_72_0_exact
  · left; rfl

theorem row_72_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 72) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_72_1 fourth_72_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_72_1
  · right; exact fifth_72_1_exact
  · left; rfl

theorem row_73_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 73) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_73_0 fourth_73_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_73_0
  · right; exact fifth_73_0_exact
  · left; rfl

theorem row_73_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 73) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_73_1 fourth_73_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_73_1
  · right; exact fifth_73_1_exact
  · left; rfl

theorem row_74_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 74) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_74_0 fourth_74_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_74_0
  · right; exact fifth_74_0_exact
  · left; rfl

theorem row_74_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 74) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_74_1 fourth_74_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_74_1
  · right; exact fifth_74_1_exact
  · left; rfl

theorem row_75_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 75) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_75_0 fourth_75_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_75_0
  · right; exact fifth_75_0_exact
  · left; rfl

theorem row_75_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 75) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_75_1 fourth_75_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_75_1
  · right; exact fifth_75_1_exact
  · left; rfl

theorem row_76_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 76) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_76_0 fourth_76_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_76_0
  · right; exact fifth_76_0_exact
  · left; rfl

theorem row_76_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 76) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_76_1 fourth_76_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_76_1
  · right; exact fifth_76_1_exact
  · left; rfl

theorem row_77_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 77) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_77_0 fourth_77_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_77_0
  · right; exact fifth_77_0_exact
  · left; rfl

theorem row_77_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 77) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_77_1 fourth_77_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_77_1
  · right; exact fifth_77_1_exact
  · left; rfl

theorem row_78_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 78) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_78_0 fourth_78_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_78_0
  · right; exact fifth_78_0_exact
  · left; rfl

theorem row_78_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 78) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_78_1 fourth_78_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_78_1
  · right; exact fifth_78_1_exact
  · left; rfl

theorem row_79_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 79) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_79_0 fourth_79_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_79_0
  · right; exact fifth_79_0_exact
  · left; rfl

theorem row_79_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 79) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_79_1 fourth_79_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_79_1
  · right; exact fifth_79_1_exact
  · left; rfl

theorem row_80_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 80) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_80_0 fourth_80_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_80_0
  · right; exact fifth_80_0_exact
  · left; rfl

theorem row_80_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 80) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_80_1 fourth_80_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_80_1
  · right; exact fifth_80_1_exact
  · left; rfl

theorem row_81_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 81) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_81_0 fourth_81_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_81_0
  · right; exact fifth_81_0_exact
  · left; rfl

theorem row_81_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 81) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_81_1 fourth_81_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_81_1
  · right; exact fifth_81_1_exact
  · left; rfl

theorem row_82_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 82) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_82_0 fourth_82_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_82_0
  · right; exact fifth_82_0_exact
  · left; rfl

theorem row_82_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 82) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_82_1 fourth_82_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_82_1
  · right; exact fifth_82_1_exact
  · left; rfl

theorem row_83_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 83) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_83_0 fourth_83_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_83_0
  · right; exact fifth_83_0_exact
  · left; rfl

theorem row_83_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 83) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_83_1 fourth_83_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_83_1
  · right; exact fifth_83_1_exact
  · left; rfl

theorem row_84_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 84) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_84_0 fourth_84_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_84_0
  · right; exact fifth_84_0_exact
  · left; rfl

theorem row_84_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 84) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_84_1 fourth_84_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_84_1
  · right; exact fifth_84_1_exact
  · left; rfl

theorem row_85_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 85) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_85_0 fourth_85_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_85_0
  · left; rfl
  · left; rfl

theorem row_85_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 85) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_85_1 fourth_85_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_85_1
  · left; rfl
  · left; rfl

theorem row_86_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 86) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_86_0 fourth_86_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_86_0
  · right; exact fifth_86_0_exact
  · left; rfl

theorem row_86_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 86) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_86_1 fourth_86_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_86_1
  · right; exact fifth_86_1_exact
  · left; rfl

theorem row_87_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 87) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_87_0 fourth_87_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_87_0
  · right; exact fifth_87_0_exact
  · left; rfl

theorem row_87_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 87) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_87_1 fourth_87_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_87_1
  · right; exact fifth_87_1_exact
  · left; rfl

theorem row_88_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 88) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_88_0 fourth_88_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_88_0
  · right; exact fifth_88_0_exact
  · left; rfl

theorem row_88_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 88) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_88_1 fourth_88_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_88_1
  · right; exact fifth_88_1_exact
  · left; rfl

theorem row_89_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 89) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_89_0 fourth_89_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_89_0
  · right; exact fifth_89_0_exact
  · left; rfl

theorem row_89_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 89) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_89_1 fourth_89_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_89_1
  · right; exact fifth_89_1_exact
  · left; rfl

theorem row_90_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 90) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_90_0 fourth_90_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_90_0
  · right; exact fifth_90_0_exact
  · left; rfl

theorem row_90_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 90) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_90_1 fourth_90_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_90_1
  · right; exact fifth_90_1_exact
  · left; rfl

theorem row_91_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 91) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_91_0 fourth_91_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_91_0
  · right; exact fifth_91_0_exact
  · left; rfl

theorem row_91_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 91) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_91_1 fourth_91_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_91_1
  · right; exact fifth_91_1_exact
  · left; rfl

theorem row_92_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 92) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_92_0 fourth_92_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_92_0
  · right; exact fifth_92_0_exact
  · left; rfl

theorem row_92_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 92) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_92_1 fourth_92_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_92_1
  · right; exact fifth_92_1_exact
  · left; rfl

theorem row_93_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 93) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_93_0 fourth_93_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_93_0
  · right; exact fifth_93_0_exact
  · left; rfl

theorem row_93_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 93) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_93_1 fourth_93_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_93_1
  · right; exact fifth_93_1_exact
  · left; rfl

theorem row_94_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 94) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_94_0 fourth_94_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_94_0
  · right; exact fifth_94_0_exact
  · left; rfl

theorem row_94_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 94) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_94_1 fourth_94_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_94_1
  · right; exact fifth_94_1_exact
  · left; rfl

theorem row_95_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 95) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_95_0 fourth_95_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_95_0
  · right; exact fifth_95_0_exact
  · left; rfl

theorem row_95_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 95) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_95_1 fourth_95_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_95_1
  · right; exact fifth_95_1_exact
  · left; rfl

theorem row_96_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 96) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_96_0 fourth_96_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_96_0
  · right; exact fifth_96_0_exact
  · left; rfl

theorem row_96_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 96) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_96_1 fourth_96_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_96_1
  · right; exact fifth_96_1_exact
  · left; rfl

theorem row_97_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 97) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_97_0 fourth_97_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_97_0
  · right; exact fifth_97_0_exact
  · left; rfl

theorem row_97_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 97) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_97_1 fourth_97_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_97_1
  · right; exact fifth_97_1_exact
  · left; rfl

theorem row_98_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 98) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_98_0 fourth_98_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_98_0
  · right; exact fifth_98_0_exact
  · left; rfl

theorem row_98_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 98) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_98_1 fourth_98_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_98_1
  · right; exact fifth_98_1_exact
  · left; rfl

theorem row_99_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 99) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_99_0 fourth_99_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_99_0
  · right; exact fifth_99_0_exact
  · left; rfl

theorem row_99_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 99) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_99_1 fourth_99_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_99_1
  · right; exact fifth_99_1_exact
  · left; rfl

theorem row_100_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 100) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_100_0 fourth_100_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_100_0
  · right; exact fifth_100_0_exact
  · left; rfl

theorem row_100_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 100) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_100_1 fourth_100_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_100_1
  · right; exact fifth_100_1_exact
  · left; rfl

theorem row_101_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 101) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_101_0 fourth_101_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_101_0
  · right; exact fifth_101_0_exact
  · left; rfl

theorem row_101_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 101) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_101_1 fourth_101_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_101_1
  · right; exact fifth_101_1_exact
  · left; rfl

theorem row_102_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 102) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_102_0 fourth_102_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_102_0
  · right; exact fifth_102_0_exact
  · left; rfl

theorem row_102_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 102) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_102_1 fourth_102_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_102_1
  · right; exact fifth_102_1_exact
  · left; rfl

theorem row_103_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 103) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_103_0 fourth_103_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_103_0
  · right; exact fifth_103_0_exact
  · left; rfl

theorem row_103_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 103) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_103_1 fourth_103_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_103_1
  · right; exact fifth_103_1_exact
  · left; rfl

theorem row_104_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 104) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_104_0 fourth_104_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_104_0
  · right; exact fifth_104_0_exact
  · left; rfl

theorem row_104_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 104) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_104_1 fourth_104_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_104_1
  · right; exact fifth_104_1_exact
  · left; rfl

theorem row_105_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 105) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_105_0 fourth_105_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_105_0
  · right; exact fifth_105_0_exact
  · left; rfl

theorem row_105_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 105) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_105_1 fourth_105_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_105_1
  · right; exact fifth_105_1_exact
  · left; rfl

theorem row_106_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 106) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_106_0 fourth_106_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_106_0
  · right; exact fifth_106_0_exact
  · left; rfl

theorem row_106_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 106) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_106_1 fourth_106_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_106_1
  · right; exact fifth_106_1_exact
  · left; rfl

theorem row_107_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 107) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_107_0 fourth_107_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_107_0
  · right; exact fifth_107_0_exact
  · left; rfl

theorem row_107_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 107) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_107_1 fourth_107_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_107_1
  · right; exact fifth_107_1_exact
  · left; rfl

theorem row_108_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 108) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_108_0 fourth_108_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_108_0
  · right; exact fifth_108_0_exact
  · left; rfl

theorem row_108_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 108) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_108_1 fourth_108_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_108_1
  · right; exact fifth_108_1_exact
  · left; rfl

theorem row_109_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 109) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_109_0 fourth_109_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_109_0
  · right; exact fifth_109_0_exact
  · left; rfl

theorem row_109_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 109) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_109_1 fourth_109_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_109_1
  · right; exact fifth_109_1_exact
  · left; rfl

theorem row_110_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 110) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_110_0 fourth_110_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_110_0
  · right; exact fifth_110_0_exact
  · left; rfl

theorem row_110_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 110) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_110_1 fourth_110_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_110_1
  · right; exact fifth_110_1_exact
  · left; rfl

theorem row_111_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 111) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_111_0 fourth_111_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_111_0
  · right; exact fifth_111_0_exact
  · left; rfl

theorem row_111_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 111) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_111_1 fourth_111_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_111_1
  · right; exact fifth_111_1_exact
  · left; rfl

theorem row_112_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 112) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_112_0 fourth_112_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_112_0
  · right; exact fifth_112_0_exact
  · left; rfl

theorem row_112_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 112) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_112_1 fourth_112_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_112_1
  · right; exact fifth_112_1_exact
  · left; rfl

theorem row_113_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 113) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_113_0 fourth_113_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_113_0
  · right; exact fifth_113_0_exact
  · left; rfl

theorem row_113_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 113) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_113_1 fourth_113_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_113_1
  · right; exact fifth_113_1_exact
  · left; rfl

theorem row_114_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 114) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_114_0 fourth_114_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_114_0
  · right; exact fifth_114_0_exact
  · left; rfl

theorem row_114_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 114) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_114_1 fourth_114_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_114_1
  · right; exact fifth_114_1_exact
  · left; rfl

theorem row_115_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 115) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_115_0 fourth_115_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_115_0
  · right; exact fifth_115_0_exact
  · left; rfl

theorem row_115_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 115) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_115_1 fourth_115_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_115_1
  · right; exact fifth_115_1_exact
  · left; rfl

theorem row_116_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 116) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_116_0 fourth_116_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_116_0
  · right; exact fifth_116_0_exact
  · left; rfl

theorem row_116_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 116) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_116_1 fourth_116_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_116_1
  · right; exact fifth_116_1_exact
  · left; rfl

theorem row_117_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 117) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_117_0 fourth_117_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_117_0
  · right; exact fifth_117_0_exact
  · left; rfl

theorem row_117_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 117) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_117_1 fourth_117_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_117_1
  · right; exact fifth_117_1_exact
  · left; rfl

theorem row_118_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 118) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_118_0 fourth_118_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_118_0
  · right; exact fifth_118_0_exact
  · left; rfl

theorem row_118_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 118) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_118_1 fourth_118_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_118_1
  · right; exact fifth_118_1_exact
  · left; rfl

theorem row_119_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 119) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_119_0 fourth_119_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_119_0
  · right; exact fifth_119_0_exact
  · left; rfl

theorem row_119_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 119) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_119_1 fourth_119_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_119_1
  · right; exact fifth_119_1_exact
  · right; exact fourth_119_1_exact

theorem row_120_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 120) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_120_0 fourth_120_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_120_0
  · right; exact fifth_120_0_exact
  · left; rfl

theorem row_120_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 120) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_120_1 fourth_120_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_120_1
  · right; exact fifth_120_1_exact
  · left; rfl

theorem row_121_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 121) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_121_0 fourth_121_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_121_0
  · right; exact fifth_121_0_exact
  · left; rfl

theorem row_121_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 121) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_121_1 fourth_121_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_121_1
  · right; exact fifth_121_1_exact
  · left; rfl

theorem row_122_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 122) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_122_0 fourth_122_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_122_0
  · right; exact fifth_122_0_exact
  · left; rfl

theorem row_122_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 122) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_122_1 fourth_122_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_122_1
  · right; exact fifth_122_1_exact
  · left; rfl

theorem row_123_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 123) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_123_0 fourth_123_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_123_0
  · right; exact fifth_123_0_exact
  · left; rfl

theorem row_123_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 123) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_123_1 fourth_123_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_123_1
  · right; exact fifth_123_1_exact
  · left; rfl

theorem row_124_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 124) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_124_0 fourth_124_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_124_0
  · right; exact fifth_124_0_exact
  · left; rfl

theorem row_124_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 124) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_124_1 fourth_124_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_124_1
  · right; exact fifth_124_1_exact
  · left; rfl

theorem row_125_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 125) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_125_0 fourth_125_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_125_0
  · right; exact fifth_125_0_exact
  · left; rfl

theorem row_125_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 125) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_125_1 fourth_125_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_125_1
  · right; exact fifth_125_1_exact
  · left; rfl

theorem row_126_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 126) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_126_0 fourth_126_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_126_0
  · right; exact fifth_126_0_exact
  · left; rfl

theorem row_126_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 126) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_126_1 fourth_126_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_126_1
  · right; exact fifth_126_1_exact
  · left; rfl

theorem row_127_0 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 127) (Packed.digits i)) 0=true := by
  apply sector_of_caps _ _ fifth_127_0 fourth_127_0 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_127_0
  · right; exact fifth_127_0_exact
  · right; exact fourth_127_0_exact

theorem row_127_1 : ∀ (i : ℕ), i<128 → checkResidues (addHigh (Packed.digits 127) (Packed.digits i)) 1=true := by
  apply sector_of_caps _ _ fifth_127_1 fourth_127_1 (by intro k; unfold Packed.digits; omega)
  · rw [certify_eq_arithmetic]; exact test_127_1
  · right; exact fifth_127_1_exact
  · left; rfl

private theorem allPacked (p : Fin 128) (z : Fin 2) : ∀ i : ℕ, i<128 →
    checkResidues (addHigh (Packed.digits p.val) (Packed.digits i)) z=true := by
  fin_cases p <;> fin_cases z
  · exact row_0_0
  · exact row_0_1
  · exact row_1_0
  · exact row_1_1
  · exact row_2_0
  · exact row_2_1
  · exact row_3_0
  · exact row_3_1
  · exact row_4_0
  · exact row_4_1
  · exact row_5_0
  · exact row_5_1
  · exact row_6_0
  · exact row_6_1
  · exact row_7_0
  · exact row_7_1
  · exact row_8_0
  · exact row_8_1
  · exact row_9_0
  · exact row_9_1
  · exact row_10_0
  · exact row_10_1
  · exact row_11_0
  · exact row_11_1
  · exact row_12_0
  · exact row_12_1
  · exact row_13_0
  · exact row_13_1
  · exact row_14_0
  · exact row_14_1
  · exact row_15_0
  · exact row_15_1
  · exact row_16_0
  · exact row_16_1
  · exact row_17_0
  · exact row_17_1
  · exact row_18_0
  · exact row_18_1
  · exact row_19_0
  · exact row_19_1
  · exact row_20_0
  · exact row_20_1
  · exact row_21_0
  · exact row_21_1
  · exact row_22_0
  · exact row_22_1
  · exact row_23_0
  · exact row_23_1
  · exact row_24_0
  · exact row_24_1
  · exact row_25_0
  · exact row_25_1
  · exact row_26_0
  · exact row_26_1
  · exact row_27_0
  · exact row_27_1
  · exact row_28_0
  · exact row_28_1
  · exact row_29_0
  · exact row_29_1
  · exact row_30_0
  · exact row_30_1
  · exact row_31_0
  · exact row_31_1
  · exact row_32_0
  · exact row_32_1
  · exact row_33_0
  · exact row_33_1
  · exact row_34_0
  · exact row_34_1
  · exact row_35_0
  · exact row_35_1
  · exact row_36_0
  · exact row_36_1
  · exact row_37_0
  · exact row_37_1
  · exact row_38_0
  · exact row_38_1
  · exact row_39_0
  · exact row_39_1
  · exact row_40_0
  · exact row_40_1
  · exact row_41_0
  · exact row_41_1
  · exact row_42_0
  · exact row_42_1
  · exact row_43_0
  · exact row_43_1
  · exact row_44_0
  · exact row_44_1
  · exact row_45_0
  · exact row_45_1
  · exact row_46_0
  · exact row_46_1
  · exact row_47_0
  · exact row_47_1
  · exact row_48_0
  · exact row_48_1
  · exact row_49_0
  · exact row_49_1
  · exact row_50_0
  · exact row_50_1
  · exact row_51_0
  · exact row_51_1
  · exact row_52_0
  · exact row_52_1
  · exact row_53_0
  · exact row_53_1
  · exact row_54_0
  · exact row_54_1
  · exact row_55_0
  · exact row_55_1
  · exact row_56_0
  · exact row_56_1
  · exact row_57_0
  · exact row_57_1
  · exact row_58_0
  · exact row_58_1
  · exact row_59_0
  · exact row_59_1
  · exact row_60_0
  · exact row_60_1
  · exact row_61_0
  · exact row_61_1
  · exact row_62_0
  · exact row_62_1
  · exact row_63_0
  · exact row_63_1
  · exact row_64_0
  · exact row_64_1
  · exact row_65_0
  · exact row_65_1
  · exact row_66_0
  · exact row_66_1
  · exact row_67_0
  · exact row_67_1
  · exact row_68_0
  · exact row_68_1
  · exact row_69_0
  · exact row_69_1
  · exact row_70_0
  · exact row_70_1
  · exact row_71_0
  · exact row_71_1
  · exact row_72_0
  · exact row_72_1
  · exact row_73_0
  · exact row_73_1
  · exact row_74_0
  · exact row_74_1
  · exact row_75_0
  · exact row_75_1
  · exact row_76_0
  · exact row_76_1
  · exact row_77_0
  · exact row_77_1
  · exact row_78_0
  · exact row_78_1
  · exact row_79_0
  · exact row_79_1
  · exact row_80_0
  · exact row_80_1
  · exact row_81_0
  · exact row_81_1
  · exact row_82_0
  · exact row_82_1
  · exact row_83_0
  · exact row_83_1
  · exact row_84_0
  · exact row_84_1
  · exact row_85_0
  · exact row_85_1
  · exact row_86_0
  · exact row_86_1
  · exact row_87_0
  · exact row_87_1
  · exact row_88_0
  · exact row_88_1
  · exact row_89_0
  · exact row_89_1
  · exact row_90_0
  · exact row_90_1
  · exact row_91_0
  · exact row_91_1
  · exact row_92_0
  · exact row_92_1
  · exact row_93_0
  · exact row_93_1
  · exact row_94_0
  · exact row_94_1
  · exact row_95_0
  · exact row_95_1
  · exact row_96_0
  · exact row_96_1
  · exact row_97_0
  · exact row_97_1
  · exact row_98_0
  · exact row_98_1
  · exact row_99_0
  · exact row_99_1
  · exact row_100_0
  · exact row_100_1
  · exact row_101_0
  · exact row_101_1
  · exact row_102_0
  · exact row_102_1
  · exact row_103_0
  · exact row_103_1
  · exact row_104_0
  · exact row_104_1
  · exact row_105_0
  · exact row_105_1
  · exact row_106_0
  · exact row_106_1
  · exact row_107_0
  · exact row_107_1
  · exact row_108_0
  · exact row_108_1
  · exact row_109_0
  · exact row_109_1
  · exact row_110_0
  · exact row_110_1
  · exact row_111_0
  · exact row_111_1
  · exact row_112_0
  · exact row_112_1
  · exact row_113_0
  · exact row_113_1
  · exact row_114_0
  · exact row_114_1
  · exact row_115_0
  · exact row_115_1
  · exact row_116_0
  · exact row_116_1
  · exact row_117_0
  · exact row_117_1
  · exact row_118_0
  · exact row_118_1
  · exact row_119_0
  · exact row_119_1
  · exact row_120_0
  · exact row_120_1
  · exact row_121_0
  · exact row_121_1
  · exact row_122_0
  · exact row_122_1
  · exact row_123_0
  · exact row_123_1
  · exact row_124_0
  · exact row_124_1
  · exact row_125_0
  · exact row_125_1
  · exact row_126_0
  · exact row_126_1
  · exact row_127_0
  · exact row_127_1

theorem solvedRows : allRows := by
  apply allRows_of_sectors
  intro a c d e f g k A C D E F G K z
  have lo := Middle.digits_bits a c d e f g k
  have hi := Middle.digits_bits A C D E F G K
  rw [←lo,←hi]
  exact allPacked ⟨_,Middle.codeBits_lt a c d e f g k⟩ z _ (Middle.codeBits_lt A C D E F G K)

/-- The odd width-five seven-pair margin, including zero leading deficit. -/
theorem local_from_eleven (h : ℤ) (x : Shape) (m : ℕ) (hh : 0≤h) (hm : 11≤m) :
    0≤localMargin 2 h (shapeList x) m := by
  by_cases zero : topTotal 2 (omitOffsets x h)=0
  · exact nonnegZero 2 h x m (by omega) hh zero
  · exact positive_of_residues capChecks2 solvedRows x h m hm (by omega)

end WangEight.Odd.Five
