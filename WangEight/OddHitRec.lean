import WangEight.OddLocal

/-! Pascal recursion for unrestricted singleton endpoint choices. -/
namespace WangEight.Odd

theorem hit_zero_row (w : ℕ) (z : ℤ) :
    hit w 0 z = if |z| ≤ (w : ℤ) then 1 else 0 := by simp [hit]

theorem hit_succ (w s : ℕ) (z : ℤ) :
    hit w (s+1) z = hit w s (z-1) + hit w s (z+1) := by
  let f (n t : ℕ) (v : ℤ) : ℕ := if |v + 2*(t : ℤ) - n| ≤ w then n.choose t else 0
  have middle (i : ℕ) : f (s+1) (i+1) z = f s i (z+1) + f s (i+1) (z-1) := by
    simp only [f, Nat.cast_add, Nat.cast_one, Nat.choose_succ_succ]
    have e₁ : z + 2*((i : ℤ)+1) - ((s : ℤ)+1) = z+1+2*(i : ℤ)-s := by ring
    have e₂ : z - 1 + 2*((i : ℤ)+1) - s = z+1+2*(i : ℤ)-s := by ring
    rw [e₁, e₂]
    split <;> simp [Nat.succ_eq_add_one]
  have first : f (s+1) 0 z = f s 0 (z-1) := by
    simp only [f, Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero,
      Nat.choose_zero_right, sub_add_eq_sub_sub, sub_right_comm z] 
  have last : f s (s+1) (z-1) = 0 := by simp [f]
  change (∑ i ∈ Finset.range ((s+1)+1), f (s+1) i z) =
    (∑ i ∈ Finset.range (s+1), f s i (z-1)) + ∑ i ∈ Finset.range (s+1), f s i (z+1)
  rw [Finset.sum_range_succ', first, Finset.sum_congr rfl (fun i _ => middle i),
    Finset.sum_add_distrib]
  have hshift : (∑ i ∈ Finset.range (s+1), f s (i+1) (z-1)) + f s 0 (z-1) =
      ∑ i ∈ Finset.range (s+1), f s i (z-1) := by
    calc
      _ = ∑ i ∈ Finset.range ((s+1)+1), f s i (z-1) := (Finset.sum_range_succ' _ _).symm
      _ = _ := by rw [Finset.sum_range_succ, last, Nat.add_zero]
  omega

end WangEight.Odd
