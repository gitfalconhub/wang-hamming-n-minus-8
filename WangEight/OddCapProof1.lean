import WangEight.OddParityBounds
import WangEight.OddCapCache1

namespace WangEight.Odd
theorem capChecks1 : capChecks 1 := by
  intro j hj hj'
  interval_cases j
  · exact blob_1_1
  · exact blob_1_2
  · exact blob_1_3
  · exact blob_1_4
  · exact blob_1_5
end WangEight.Odd
