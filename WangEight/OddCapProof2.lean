import WangEight.OddParityBounds
import WangEight.OddCapCache2

namespace WangEight.Odd
theorem capChecks2 : capChecks 2 := by
  intro j hj hj'
  interval_cases j
  · exact blob_2_1
  · exact blob_2_2
  · exact blob_2_3
  · exact blob_2_4
  · exact blob_2_5
end WangEight.Odd
