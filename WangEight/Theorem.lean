import WangEight.SmallWords
import WangEight.EvenAll
import WangEight.OddAll

namespace WangEight

/-- Wang's binary-word inequality at cutoff n−8, in the counting definition
from the original formal statement. -/
theorem wang_n_minus_eight {n d : ℕ} (hn : 8≤n) (hd : 2*d<n) (y : Fin n → Fin 2) :
    Original.volume n (n-8) d y ≤ Original.volume n (n-8) d (fun _ => 1) :=
  of_ranges (fun _ _ lo hi dist center=>wang_small lo hi dist center)
    (fun _ _ m dist center=>wang_even_from_eleven m dist center)
    (fun _ _ m dist center=>wang_odd_from_eleven m dist center) hn hd y

/-- Lean natural subtraction is zero below eight, which also gives a valid cutoff. -/
theorem wang_nat_sub_eight {n d : ℕ} (hd : 2*d<n) (y : Fin n → Fin 2) :
    Original.volume n (n-8) d y ≤ Original.volume n (n-8) d (fun _ => 1) := by
  by_cases hn : 8≤n
  · exact wang_n_minus_eight hn hd y
  rw [←Original.volume_eq,←Original.volume_eq]
  exact wang_small_nat (by omega) hd y

#print axioms wang_n_minus_eight
#print axioms wang_nat_sub_eight

end WangEight
