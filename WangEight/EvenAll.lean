import WangEight.EvenFromTwelve
import WangEight.Small22

namespace WangEight
open Words

/-- Every even length from 22 onward. At length 22 the complementary count for at most six changes
is checked by the word recurrence. The local seven-pair inequalities apply from length 24. -/
theorem wang_even_from_eleven {m d : ℕ} (hm : 11≤m) (hd : 2*d<2*m) (y : Word (2*m)) :
    volume (2*m) (2*m-8) d y ≤ volume (2*m) (2*m-8) d (ones (2*m)) := by
  by_cases base : m=11
  · subst m
    exact wang_length_22 hd y
  · exact wang_even_from_twelve (by omega) hd y

end WangEight
