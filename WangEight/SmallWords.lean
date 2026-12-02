import WangEight.CheckedRanges
import WangEight.Small16
import WangEight.Small17
import WangEight.Small18
import WangEight.Small19
import WangEight.Small20
import WangEight.Small21

namespace WangEight
open Words FiniteCube

/-- Every word and every admissible radius at the fourteen lengths 8 through 21. -/
theorem wang_small {n d : ℕ} (lo : 8≤n) (hi : n≤21) (hd : 2*d<n) (y : Word n) :
    volume n (n-8) d y ≤ volume n (n-8) d (ones n) := by
  by_cases first : n≤13
  · exact wang_eight_through_thirteen lo first hd y
  have second : 14≤n := by omega
  apply of_critCheck lo hd
  interval_cases n
  · exact checks14
  · exact checks15
  · exact checks16
  · exact checks17
  · exact checks18
  · exact checks19
  · exact checks20
  · exact checks21

/-- Natural subtraction also defines the saturated cutoff for lengths below eight. -/
theorem wang_small_nat {n d : ℕ} (hi : n≤21) (hd : 2*d<n) (y : Word n) :
    volume n (n-8) d y ≤ volume n (n-8) d (ones n) := by
  by_cases lo : 8≤n
  · exact wang_small lo hi hd y
  apply of_lengthCheck _ hd y
  have upper : n≤7 := by omega
  interval_cases n <;> decide +kernel

end WangEight
