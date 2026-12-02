import WangEight.OddFast

/-! Suffix deficits suffice for every length because the incidence weights increase. -/
namespace WangEight.Odd

private theorem consecutive_weights (m j : ℕ) (hm : 7 ≤ m) (hj : 1 ≤ j) (hj' : j ≤ 5) :
    weight m j ≤ weight m (j+1) := by
  change ((WangEight.incidenceWeight m j : ℕ) : ℤ) ≤ (WangEight.incidenceWeight m (j+1) : ℕ)
  apply Int.ofNat_le_ofNat_of_le
  unfold WangEight.incidenceWeight
  have hfac : 7-j = (7-(j+1))+1 := by omega
  have hdesc : (j+1)-1 = (j-1)+1 := by omega
  conv_lhs => rw [hfac, Nat.factorial_succ]
  conv_rhs => rw [hdesc, Nat.descFactorial_succ]
  have hstep : 7-(j+1)+1 ≤ m-1-(j-1) := by omega
  calc
    _ = (7-(j+1)+1)*((7-(j+1)).factorial * (m-1).descFactorial (j-1)) := by ac_rfl
    _ ≤ (m-1-(j-1))*((7-(j+1)).factorial * (m-1).descFactorial (j-1)) := Nat.mul_le_mul_right _ hstep
    _ = _ := by ac_rfl

def suffixSafe (a₁ a₂ a₃ a₄ a₅ : ℤ) : Bool :=
  let s₅ := a₅
  let s₄ := a₄+s₅
  let s₃ := a₃+s₄
  let s₂ := a₂+s₃
  let s₁ := a₁+s₂
  decide (0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ s₃ ∧ 0 ≤ s₄ ∧ 0 ≤ s₅)

def shapeCheck (b : Fin 3) (h : ℤ) (xs : List ℤ) : Bool :=
  suffixSafe (fastD b h xs 1) (fastD b h xs 2) (fastD b h xs 3) (fastD b h xs 4) (fastD b h xs 5)

theorem all_lengths_of_safe (b : Fin 3) (h : ℤ) (xs : List ℤ) (m : ℕ) (hm : 7 ≤ m)
    (ht : signedDeficit b h xs 6 = 0) (hc : shapeCheck b h xs = true) :
    0 ≤ localMargin b h xs m := by
  simp only [shapeCheck, suffixSafe, decide_eq_true_eq] at hc
  rw [← signed_eq_fast b h xs 1 (by decide)] at hc
  rw [← signed_eq_fast b h xs 2 (by decide)] at hc
  rw [← signed_eq_fast b h xs 3 (by decide)] at hc
  rw [← signed_eq_fast b h xs 4 (by decide)] at hc
  rw [← signed_eq_fast b h xs 5 (by decide)] at hc
  obtain ⟨s₁,s₂,s₃,s₄,s₅⟩ := hc
  have w₁ : 0 ≤ weight m 1 := Int.natCast_nonneg _
  have w2 := sub_nonneg.mpr (consecutive_weights m 1 hm (by decide) (by decide))
  have w3 := sub_nonneg.mpr (consecutive_weights m 2 hm (by decide) (by decide))
  have w4 := sub_nonneg.mpr (consecutive_weights m 3 hm (by decide) (by decide))
  have w5 := sub_nonneg.mpr (consecutive_weights m 4 hm (by decide) (by decide))
  unfold localMargin weightedSum
  rw [ht]
  linarith only [mul_nonneg w₁ s₁, mul_nonneg w2 s₂, mul_nonneg w3 s₃,
    mul_nonneg w4 s₄, mul_nonneg w5 s₅]

end WangEight.Odd
