import WangEight.Small13
import WangEight.EvenShort
import WangEight.WordTheorems

namespace WangEight
open Words

/-- Direct comparison of Wang's ball volumes at every even length at least 60. -/
theorem wang_even_from_sixty {m d : ℕ} (hm : 30 ≤ m) (hd : 2*d < 2*m) (y : Word (2*m)) :
    volume (2*m) (2*m-8) d y ≤ volume (2*m) (2*m-8) d (ones (2*m)) := by
  apply even_volume_le_of_three (by omega) hd
  intro b
  apply even_middle_of_supports (by omega)
  intro h xs hx
  have hbase : Even.shortBase b ≤ xs.length := by
    unfold Even.shortBase
    split <;> first | omega | (split <;> omega)
  simpa only [hx] using Even.short_supports b h xs hbase

/-- A separate direct enumeration verifies every original center and radius at
these small lengths. -/
theorem wang_eight_through_thirteen {n d : ℕ} (lo : 8 ≤ n) (hi : n ≤ 13)
    (hd : 2*d < n) (y : Word n) : volume n (n-8) d y ≤ volume n (n-8) d (ones n) := by
  apply FiniteCube.of_lengthCheck _ hd
  interval_cases n
  · exact FiniteCube.checks8
  · exact FiniteCube.checks9
  · exact FiniteCube.checks10
  · exact FiniteCube.checks11
  · exact FiniteCube.checks12
  · exact FiniteCube.checks13


end WangEight
