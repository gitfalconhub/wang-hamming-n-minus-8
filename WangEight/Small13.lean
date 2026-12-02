import WangEight.FiniteCheck

namespace WangEight.FiniteCube

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem checks8 : lengthCheck 8 = true := by decide +kernel

theorem checks9 : lengthCheck 9 = true := by decide +kernel

theorem checks10 : lengthCheck 10 = true := by decide +kernel

theorem checks11 : lengthCheck 11 = true := by decide +kernel

theorem checks12 : lengthCheck 12 = true := by decide +kernel

theorem checks13 : lengthCheck 13 = true := by decide +kernel

end WangEight.FiniteCube
