import WangEight.Original
import WangEight.PhysicalOdd

namespace WangEight
open Words

/-- The three local band comparisons imply the original inequality at even length. -/
theorem even_of_physical {m d : ℕ} (hm : 7≤m) (hd : 2*d<2*m)
    (y : Word (2*m))
    (cert : ∀ (b : Fin 3) (h : ℤ) (x : Odd.Shape), Physical.Limits m h x →
      0 ≤ Even.localMargin b h (Odd.shapeList x) m) :
    volume (2*m) (2*m-8) d y ≤ volume (2*m) (2*m-8) d (ones (2*m)) := by
  apply even_volume_le_of_three (by omega) hd
  intro b
  exact Physical.even_band_of_local hm b _ (cert b)

/-- The three local band comparisons imply the original inequality at odd length. -/
theorem odd_of_physical {m d : ℕ} (hm : 7≤m) (hd : 2*d<2*m+1)
    (y : Word (2*m+1))
    (cert : ∀ (b : Fin 3) (h : ℤ) (x : Odd.Shape), Physical.Limits m h x →
      0 ≤ Odd.localMargin b h (Odd.shapeList x) m) :
    volume (2*m+1) (2*m+1-8) d y ≤ volume (2*m+1) (2*m+1-8) d (ones (2*m+1)) := by
  apply odd_volume_le_of_three (by omega) hd
  intro b
  exact Physical.odd_band_of_local hm b _ (cert b)

/-- Split the target exactly at the finite direct check and the two local
certificate families. This theorem is the assembly lemma for the cutoff. -/
theorem of_ranges
    (small : ∀ (n d : ℕ), 8≤n → n≤21 → 2*d<n → ∀ y : Word n,
      volume n (n-8) d y ≤ volume n (n-8) d (ones n))
    (evenLength : ∀ (m d : ℕ), 11≤m → 2*d<2*m → ∀ y : Word (2*m),
      volume (2*m) (2*m-8) d y ≤ volume (2*m) (2*m-8) d (ones (2*m)))
    (oddLength : ∀ (m d : ℕ), 11≤m → 2*d<2*m+1 → ∀ y : Word (2*m+1),
      volume (2*m+1) (2*m+1-8) d y ≤ volume (2*m+1) (2*m+1-8) d (ones (2*m+1)))
    {n d : ℕ} (hn : 8 ≤ n) (hd : 2*d < n) (y : Fin n → Fin 2) :
    Original.volume n (n-8) d y ≤ Original.volume n (n-8) d (fun _ => 1) := by
  rw [←Original.volume_eq,←Original.volume_eq]
  by_cases hs : n≤21
  · exact small n d hn hs hd y
  let m := n/2
  have hm : 11≤m := by dsimp [m]; omega
  have par : n=2*m ∨ n=2*m+1 := by dsimp [m]; omega
  rcases par with he|ho
  · revert y
    rw [he] at hd ⊢
    exact evenLength m d hm hd
  · revert y
    rw [ho] at hd ⊢
    exact oddLength m d hm hd

end WangEight
