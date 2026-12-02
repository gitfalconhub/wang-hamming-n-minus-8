import WangEight.OddParityBounds
import WangEight.OddCapCache0

namespace WangEight.Odd
theorem capChecks0 : capChecks 0 := by
  intro j hj hj'
  interval_cases j
  · exact blob_0_1
  · exact blob_0_2
  · exact blob_0_3
  · exact blob_0_4
  · exact blob_0_5
end WangEight.Odd
