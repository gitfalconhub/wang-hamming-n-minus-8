import WangEight.Small22Part0
import WangEight.Small22Part1
import WangEight.Small22Part2
import WangEight.Small22Part3
import WangEight.Small22Part4
import WangEight.Small22Part5
import WangEight.Small22Part6
import WangEight.Small22Part7
import WangEight.Small22Part8
import WangEight.Small22Part9
import WangEight.Small22Part10
import WangEight.Small22Part11
import WangEight.Small22Part12
import WangEight.Small22Part13
import WangEight.Small22Part14
import WangEight.Small22Part15
import WangEight.Small22Conversion

namespace WangEight
open Words FiniteCube

theorem wang_length_22 {d : ℕ} (hd : 2*d<22) (y : Word 22) :
    volume 22 (22-8) d y ≤ volume 22 (22-8) d (ones 22) := by
  apply of_low_radix (by decide) hd (0x800000 : ℕ) (by decide)
  apply half_low_radix
  rw [small22_explore]
  change Small22Core.explore 21 (Small22Core.left Small22Core.initial)=true
  iterate 4 (all_goals apply Small22Core.split)
  · exact Small22Core.part0
  · exact Small22Core.part1
  · exact Small22Core.part2
  · exact Small22Core.part3
  · exact Small22Core.part4
  · exact Small22Core.part5
  · exact Small22Core.part6
  · exact Small22Core.part7
  · exact Small22Core.part8
  · exact Small22Core.part9
  · exact Small22Core.part10
  · exact Small22Core.part11
  · exact Small22Core.part12
  · exact Small22Core.part13
  · exact Small22Core.part14
  · exact Small22Core.part15

end WangEight
