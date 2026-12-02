import WangEight.Words
import Mathlib.Algebra.BigOperators.ModEq

namespace WangEight.FiniteCube
open Finset

def cumulative (B d p : ℕ) := p % B^(d+1) % (B-1)

/-- In a base larger than the number of summands plus one, the two remainders
count exactly the terms whose exponent is at most the radius. -/
theorem cumulative_correct {α : Type*} (s : Finset α) (f : α → ℕ) (d B : ℕ)
    (hb : s.card + 1 < B) :
    cumulative B d (∑ x ∈ s, B ^ f x) = (s.filter (fun x => f x ≤ d)).card := by
  let L := s.filter (fun x => f x ≤ d)
  let H := s.filter (fun x => ¬f x ≤ d)
  have eq : (∑ x ∈ L, B^f x) + (∑ x ∈ H, B^f x) = ∑ x ∈ s, B^f x :=
    sum_filter_add_sum_filter_not s (fun x => f x ≤ d) _
  have high : B^(d+1) ∣ ∑ x ∈ H, B^f x := by
    apply Finset.dvd_sum
    intro x hx
    exact pow_dvd_pow B (by have := (mem_filter.mp hx).2; omega)
  have hcard : L.card ≤ s.card := card_filter_le _ _
  have low : (∑ x ∈ L, B^f x) < B^(d+1) := calc
    _ ≤ ∑ _x ∈ L, B^d := by
      apply sum_le_sum
      intro x hx
      exact Nat.pow_le_pow_right (by omega) (mem_filter.mp hx).2
    _ = L.card * B^d := by simp
    _ < B*B^d := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ = _ := by rw [pow_succ, Nat.mul_comm]
  have base : B ≡ 1 [MOD B-1] := by
    change B % (B-1) = 1 % (B-1)
    nth_rw 1 [show B=(B-1)+1 by omega]
    simp
  have residues : (∑ x ∈ L, B^f x) ≡ L.card [MOD B-1] := by
    trans ∑ _x ∈ L, 1
    · apply Nat.ModEq.sum
      intro x _
      simpa using base.pow (f x)
    · simp [Nat.ModEq]
  unfold cumulative
  rw [←eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd high, Nat.mod_eq_of_lt low, Nat.add_zero,
      Nat.mod_eq_of_lt low]
  exact Eq.trans residues (Nat.mod_eq_of_lt (show L.card < B-1 by omega))

end WangEight.FiniteCube
