import WangEight.Small21Part0
import WangEight.Small21Part1
import WangEight.Small21Part2
import WangEight.Small21Part3
import WangEight.Small21Part4
import WangEight.Small21Part5
import WangEight.Small21Part6
import WangEight.Small21Part7
import WangEight.Small21Conversion

namespace WangEight.FiniteCube

theorem checks21 : critCheck 21 = true := by
  apply check_half 20
  rw [small21_explore]
  change WangEight.Small21Core.explore 20 (WangEight.Small21Core.left WangEight.Small21Core.initial)=true
  iterate 3 (all_goals apply WangEight.Small21Core.split)
  · exact WangEight.Small21Core.part0
  · exact WangEight.Small21Core.part1
  · exact WangEight.Small21Core.part2
  · exact WangEight.Small21Core.part3
  · exact WangEight.Small21Core.part4
  · exact WangEight.Small21Core.part5
  · exact WangEight.Small21Core.part6
  · exact WangEight.Small21Core.part7

end WangEight.FiniteCube
