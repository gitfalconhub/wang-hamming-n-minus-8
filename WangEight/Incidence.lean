import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset

/-! The seven-subset double count in the even-length proof at cutoff n − 8.
All deficits are signed, and the local inequalities enter as hypotheses. -/

namespace WangEight

open Finset

variable {α : Type*} [DecidableEq α]

/-- Summing signed contributions on nested subsets counts each support once
for every extension of its size to a seven-element subset. -/
theorem seven_subset_sum (S : Finset α) (j : ℕ) (hj : j ≤ 7) (f : Finset α → ℤ) :
    ∑ H ∈ S.powersetCard 7, ∑ T ∈ H.powersetCard j, f T =
      ((S.card - j).choose (7 - j) : ℤ) * ∑ T ∈ S.powersetCard j, f T := by
  classical
  calc
    _ = ∑ H ∈ S.powersetCard 7, ∑ T ∈ S.powersetCard j, if T ⊆ H then f T else 0 := by
      apply sum_congr rfl
      intro H hH
      have hHS := (mem_powersetCard.mp hH).1
      have hfilter : H.powersetCard j = (S.powersetCard j).filter (· ⊆ H) := by
        ext T
        simp only [mem_powersetCard, mem_filter]
        exact ⟨fun ⟨h, hc⟩ => ⟨⟨h.trans hHS, hc⟩, h⟩, fun ⟨⟨_, hc⟩, h⟩ => ⟨h, hc⟩⟩
      rw [hfilter, sum_filter]
    _ = ∑ T ∈ S.powersetCard j, ∑ H ∈ S.powersetCard 7, if T ⊆ H then f T else 0 :=
      sum_comm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro T hT
      obtain ⟨hTS, hcard⟩ := mem_powersetCard.mp hT
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        card_filter_powersetCard_subset T S 7 hTS (hcard ▸ hj), hcard]

/-- The coefficient of the degree-j deficit in the local polynomial. -/
def incidenceWeight (m j : ℕ) : ℕ := (7-j).factorial * (m-1).descFactorial (j-1)

/-- Multiplicity cancels the degree-dependent weight, uniformly for all positive
support sizes through seven. -/
theorem weight_mul_extensions (m j : ℕ) (hj : 1 ≤ j) (hj7 : j ≤ 7) :
    incidenceWeight m j * (m-j).choose (7-j) = (m-1).descFactorial 6 := by
  have chain := Nat.descFactorial_mul_descFactorial (n := m-1) (m := 6) (k := j-1) (by omega)
  have h₁ : m-1-(j-1) = m-j := by omega
  have h₂ : 6-(j-1) = 7-j := by omega
  rw [h₁, h₂] at chain
  unfold incidenceWeight
  rw [← chain, Nat.descFactorial_eq_factorial_mul_choose (m-j) (7-j)]
  ac_rfl

/-- Nonnegative seven-group certificate margins imply a nonnegative global sum
of signed deficits from the six nonempty support sizes. -/
theorem global_nonneg_of_seven (S : Finset α) (hS : 7 ≤ S.card) (f : Finset α → ℤ)
    (hlocal : ∀ H ∈ S.powersetCard 7,
      0 ≤ ∑ j ∈ Icc 1 6, (incidenceWeight S.card j : ℤ) * ∑ T ∈ H.powersetCard j, f T) :
    0 ≤ ∑ j ∈ Icc 1 6, ∑ T ∈ S.powersetCard j, f T := by
  classical
  have htotal := sum_nonneg hlocal
  rw [sum_comm] at htotal
  have heq : (∑ j ∈ Icc 1 6, ∑ H ∈ S.powersetCard 7,
        (incidenceWeight S.card j : ℤ) * ∑ T ∈ H.powersetCard j, f T) =
      ((S.card-1).descFactorial 6 : ℤ) * ∑ j ∈ Icc 1 6, ∑ T ∈ S.powersetCard j, f T := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hj
    have hseven : j ≤ 7 := by omega
    rw [← mul_sum, seven_subset_sum S j hseven, ← mul_assoc]
    congr 1
    exact_mod_cast weight_mul_extensions S.card j hlo hseven
  rw [heq] at htotal
  have hposNat : 0 < (S.card-1).descFactorial 6 := Nat.descFactorial_pos.mpr (by omega)
  have hpos : (0 : ℤ) < (S.card-1).descFactorial 6 := by exact_mod_cast hposNat
  exact nonneg_of_mul_nonneg_right htotal hpos

end WangEight
