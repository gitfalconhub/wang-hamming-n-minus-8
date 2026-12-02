import WangEight.Reference
import WangEight.WordsRadii
import WangEight.EndpointOdd
import WangEight.EvenTotals

/-! From arbitrary paired-support inequalities to Wang's original word counts.
The large-even result has only the stated size and radius hypotheses. -/
namespace WangEight
open Words Prefix Endpoints

private theorem word_middle_scan {n d : ℕ} (hd : 2*d+2 ≤ n) (y : Word n) :
    middle d y = 2 * Endpoints.scan (accept (n-2*d-2)) (heights (spins y) 0) 0 (-1) (-total y) := by
  cases n with
  | zero => omega
  | succ n => exact middle_eq_scan hd y

/-- A single local support comparison implies its sharp even-length word band. -/
theorem even_middle_of_supports {m : ℕ} (hm : 3 ≤ m) (b : Fin 3) (y : Word (2*m))
    (profiles : ∀ (h : ℤ) (xs : List ℤ), xs.length = m →
      (xs.sublists.map (Even.supportHits b h)).sum ≤
      ((List.replicate m (0:ℤ)).sublists.map (Even.supportHits b 0)).sum) :
    middle (m-1-b.val) y ≤ middle (m-1-b.val) (alternating (2*m)) := by
  have hb := b.isLt
  have hd : 2*(m-1-b.val)+2 ≤ 2*m := by omega
  have hw : 2*m - 2*(m-1-b.val)-2=2*b.val := by omega
  obtain ⟨h,xs,hx,ht,he⟩ := even_pair_representation m y
  obtain ⟨hrt,hre⟩ := reference_even m
  rw [word_middle_scan hd y, word_middle_scan hd, hw,he,ht,hre,hrt]
  rw [show -(2*h) = -2*h by ring, even_scan]
  rw [show -(0 : ℤ) = -2*0 by ring, even_scan]
  exact Nat.mul_le_mul_left _ (profiles h xs hx)

/-- A single local support comparison implies its sharp odd-length word band.
Complement and rotate before realizing the terminal positive spin. -/
theorem odd_middle_of_supports {m : ℕ} (hm : 3 ≤ m) (b : Fin 3) (y : Word (2*m+1))
    (profiles : ∀ (h : ℤ) (xs : List ℤ), 0≤h → xs.length=m →
      (xs.sublists.map (Odd.supportHits b h)).sum ≤
      ((List.replicate m (0:ℤ)).sublists.map (Odd.supportHits b 0)).sum) :
    middle (m-1-b.val) y ≤ middle (m-1-b.val) (alternating (2*m+1)) := by
  have hb := b.isLt
  have hd : 2*(m-1-b.val)+2 ≤ 2*m+1 := by omega
  have hw : 2*m+1 - 2*(m-1-b.val)-2=2*b.val+1 := by omega
  obtain ⟨z,same,hpos,last⟩ := Normalization.odd_normalize m y
  obtain ⟨h,xs,hh,hx,ht,he⟩ := odd_pair_representation m z hpos last
  obtain ⟨hrt,hre⟩ := reference_odd m
  rw [←same,word_middle_scan hd z,word_middle_scan hd,hw,he,ht,hre,hrt,odd_scan]
  have ref := odd_scan b 0 (List.replicate m 0)
  simp only [mul_zero,zero_add] at ref
  rw [ref]
  exact Nat.mul_le_mul_left _ (profiles h xs hh hx)

/-- The original Wang inequality for every even length n = 2m ≥ 186 at
cutoff n − 8, with arbitrary center and every allowed radius. -/
theorem wang_even_large {m d : ℕ} (hm : 93 ≤ m) (hd : 2*d < 2*m) (y : Word (2*m)) :
    volume (2*m) (2*m-8) d y ≤ volume (2*m) (2*m-8) d (ones (2*m)) := by
  apply even_volume_le_of_three (by omega) hd
  intro b
  apply even_middle_of_supports (by omega)
  intro h xs hx
  have hbase : Even.largeBase b ≤ xs.length := by
    unfold Even.largeBase; split <;> first | omega | (split <;> omega)
  simpa only [hx] using Even.all_supports_le b h xs hbase

end WangEight
