import WangEight.EvenBounds

namespace WangEight.Even

def weight (m j : ℕ) : ℤ := ((7-j).factorial * (m-1).descFactorial (j-1) : ℕ)

def weightedSum (m : ℕ) (d : ℕ → ℤ) : ℤ :=
  weight m 1*d 1 + weight m 2*d 2 + weight m 3*d 3 +
    weight m 4*d 4 + weight m 5*d 5 + weight m 6*d 6

def localMargin (b : Fin 3) (h : ℤ) (xs : List ℤ) (m : ℕ) : ℤ :=
  weightedSum m (signedDeficit b h xs)

theorem localMargin_eq_sum (b : Fin 3) (h : ℤ) (xs : List ℤ) (m : ℕ) :
    localMargin b h xs m = ∑ j ∈ Finset.Icc 1 6, weight m j * signedDeficit b h xs j := by
  rw [show Finset.Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide]
  simp [localMargin, weightedSum]
  ring

def largeBase (b : Fin 3) : ℕ := if b.val=0 then 93 else if b.val=1 then 79 else 51

def worst (b : Fin 3) (j : ℕ) : ℤ :=
  if j=6 then topGain b else -(Nat.choose 7 j : ℤ) * lossCap b j

private theorem arithmetic0 (t : ℕ) : 0 ≤ weightedSum (t+93) (worst 0) := by
  have d1 : worst 0 1 = (-7 : ℤ) := by decide
  have d2 : worst 0 2 = (-21 : ℤ) := by decide
  have d3 : worst 0 3 = (-140 : ℤ) := by decide
  have d4 : worst 0 4 = (-280 : ℤ) := by decide
  have d5 : worst 0 5 = (-210 : ℤ) := by decide
  have d6 : worst 0 6 = (5 : ℤ) := by decide
  simp only [weightedSum, d1,d2,d3,d4,d5,d6, weight, Nat.descFactorial_succ]
  have a1 : t+93-1-0=t+92 := by omega
  have a2 : t+93-1-1=t+91 := by omega
  have a3 : t+93-1-2=t+90 := by omega
  have a4 : t+93-1-3=t+89 := by omega
  have a5 : t+93-1-4=t+88 := by omega
  have a6 : t+93-1-5=t+87 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, a1, a2, a3, a4, a5, a6]
  ring_nf
  positivity

private theorem arithmetic1 (t : ℕ) : 0 ≤ weightedSum (t+79) (worst 1) := by
  have d1 : worst 1 1 = (0 : ℤ) := by decide
  have d2 : worst 1 2 = (-21 : ℤ) := by decide
  have d3 : worst 1 3 = (-140 : ℤ) := by decide
  have d4 : worst 1 4 = (-420 : ℤ) := by decide
  have d5 : worst 1 5 = (-315 : ℤ) := by decide
  have d6 : worst 1 6 = (9 : ℤ) := by decide
  simp only [weightedSum, d1,d2,d3,d4,d5,d6, weight, Nat.descFactorial_succ]
  have a1 : t+79-1-0=t+78 := by omega
  have a2 : t+79-1-1=t+77 := by omega
  have a3 : t+79-1-2=t+76 := by omega
  have a4 : t+79-1-3=t+75 := by omega
  have a5 : t+79-1-4=t+74 := by omega
  have a6 : t+79-1-5=t+73 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, a1, a2, a3, a4, a5, a6]
  ring_nf
  positivity

private theorem arithmetic2 (t : ℕ) : 0 ≤ weightedSum (t+51) (worst 2) := by
  have d1 : worst 2 1 = (0 : ℤ) := by decide
  have d2 : worst 2 2 = (0 : ℤ) := by decide
  have d3 : worst 2 3 = (-35 : ℤ) := by decide
  have d4 : worst 2 4 = (-140 : ℤ) := by decide
  have d5 : worst 2 5 = (-105 : ℤ) := by decide
  have d6 : worst 2 6 = (5 : ℤ) := by decide
  simp only [weightedSum, d1,d2,d3,d4,d5,d6, weight, Nat.descFactorial_succ]
  have a1 : t+51-1-0=t+50 := by omega
  have a2 : t+51-1-1=t+49 := by omega
  have a3 : t+51-1-2=t+48 := by omega
  have a4 : t+51-1-3=t+47 := by omega
  have a5 : t+51-1-4=t+46 := by omega
  have a6 : t+51-1-5=t+45 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, a1, a2, a3, a4, a5, a6]
  ring_nf
  positivity


theorem large_nonneg (b : Fin 3) (h : ℤ) (xs : List ℤ)
    (hx : xs.length=7) (m : ℕ) (hm : largeBase b≤m) : 0 ≤ localMargin b h xs m := by
  obtain hz | hp := top_gain_signed b h xs
  · simp [localMargin, weightedSum, fixed_zero b h xs hx hz]
  · have lo (j : ℕ) (hj : j<6) : worst b j ≤ signedDeficit b h xs j := by
      simpa [worst, show j ≠ 6 by omega, hx] using signed_lower_bound b h xs j hj
    have hi : worst b 6 ≤ signedDeficit b h xs 6 := by simpa [worst] using hp
    have wn (j : ℕ) : 0 ≤ weight m j := by unfold weight; positivity
    have ar : 0 ≤ weightedSum m (worst b) := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hm
      rw [ht, Nat.add_comm]
      fin_cases b
      · exact arithmetic0 t
      · exact arithmetic1 t
      · exact arithmetic2 t
    apply ar.trans
    unfold localMargin weightedSum
    gcongr <;> first | exact hi | exact lo _ (by decide) | exact wn _

end WangEight.Even
