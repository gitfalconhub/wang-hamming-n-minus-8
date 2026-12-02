import WangEight.OddBounds
import WangEight.Incidence

/-! Large top loss pays for all lower supports without any shape restriction. -/
namespace WangEight.Odd

def weight (m j : ℕ) : ℤ := (WangEight.incidenceWeight m j : ℤ)

def weightedSum (m : ℕ) (d : ℕ → ℤ) : ℤ :=
  weight m 1*d 1 + weight m 2*d 2 + weight m 3*d 3 +
    weight m 4*d 4 + weight m 5*d 5 + weight m 6*d 6

def localMargin (b : Fin 3) (h : ℤ) (xs : List ℤ) (m : ℕ) : ℤ :=
  weightedSum m (signedDeficit b h xs)

theorem localMargin_eq_sum (b : Fin 3) (h : ℤ) (xs : List ℤ) (m : ℕ) :
    localMargin b h xs m = ∑ j ∈ Finset.Icc 1 6, (WangEight.incidenceWeight m j : ℤ) * signedDeficit b h xs j := by
  rw [show Finset.Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide]
  simp [localMargin, weightedSum, weight]
  ring

def worst (b : Fin 3) (top : ℕ) (j : ℕ) : ℤ :=
  if j=6 then top else -(Nat.choose 7 j : ℤ) * lossCap b j

private theorem arithAny0 (t : ℕ) : 0 ≤ weightedSum (t+56) (worst 0 14) := by
  have d1 : worst 0 14 1 = (-7 : ℤ) := by decide
  have d2 : worst 0 14 2 = (-63 : ℤ) := by decide
  have d3 : worst 0 14 3 = (-315 : ℤ) := by decide
  have d4 : worst 0 14 4 = (-665 : ℤ) := by decide
  have d5 : worst 0 14 5 = (-315 : ℤ) := by decide
  have d6 : worst 0 14 6 = (14 : ℤ) := by decide
  simp only [weightedSum, d1,d2,d3,d4,d5,d6, weight, WangEight.incidenceWeight, Nat.descFactorial_succ]
  have a0 : t+56-1-0=t+55 := by omega
  have a1 : t+56-1-1=t+54 := by omega
  have a2 : t+56-1-2=t+53 := by omega
  have a3 : t+56-1-3=t+52 := by omega
  have a4 : t+56-1-4=t+51 := by omega
  have a5 : t+56-1-5=t+50 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, a0, a1, a2, a3, a4, a5]
  ring_nf
  positivity

private theorem arithAny1 (t : ℕ) : 0 ≤ weightedSum (t+47) (worst 1 14) := by
  have d1 : worst 1 14 1 = (0 : ℤ) := by decide
  have d2 : worst 1 14 2 = (-21 : ℤ) := by decide
  have d3 : worst 1 14 3 = (-175 : ℤ) := by decide
  have d4 : worst 1 14 4 = (-490 : ℤ) := by decide
  have d5 : worst 1 14 5 = (-252 : ℤ) := by decide
  have d6 : worst 1 14 6 = (14 : ℤ) := by decide
  simp only [weightedSum, d1,d2,d3,d4,d5,d6, weight, WangEight.incidenceWeight, Nat.descFactorial_succ]
  have a0 : t+47-1-0=t+46 := by omega
  have a1 : t+47-1-1=t+45 := by omega
  have a2 : t+47-1-2=t+44 := by omega
  have a3 : t+47-1-3=t+43 := by omega
  have a4 : t+47-1-4=t+42 := by omega
  have a5 : t+47-1-5=t+41 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, a0, a1, a2, a3, a4, a5]
  ring_nf
  positivity

private theorem arithAny2 (t : ℕ) : 0 ≤ weightedSum (t+31) (worst 2 6) := by
  have d1 : worst 2 6 1 = (0 : ℤ) := by decide
  have d2 : worst 2 6 2 = (0 : ℤ) := by decide
  have d3 : worst 2 6 3 = (-35 : ℤ) := by decide
  have d4 : worst 2 6 4 = (-105 : ℤ) := by decide
  have d5 : worst 2 6 5 = (-63 : ℤ) := by decide
  have d6 : worst 2 6 6 = (6 : ℤ) := by decide
  simp only [weightedSum, d1,d2,d3,d4,d5,d6, weight, WangEight.incidenceWeight, Nat.descFactorial_succ]
  have a0 : t+31-1-0=t+30 := by omega
  have a1 : t+31-1-1=t+29 := by omega
  have a2 : t+31-1-2=t+28 := by omega
  have a3 : t+31-1-3=t+27 := by omega
  have a4 : t+31-1-4=t+26 := by omega
  have a5 : t+31-1-5=t+25 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, a0, a1, a2, a3, a4, a5]
  ring_nf
  positivity

private theorem arithHigh0 (t : ℕ) : 0 ≤ weightedSum (t+19) (worst 0 67) := by
  have d1 : worst 0 67 1 = (-7 : ℤ) := by decide
  have d2 : worst 0 67 2 = (-63 : ℤ) := by decide
  have d3 : worst 0 67 3 = (-315 : ℤ) := by decide
  have d4 : worst 0 67 4 = (-665 : ℤ) := by decide
  have d5 : worst 0 67 5 = (-315 : ℤ) := by decide
  have d6 : worst 0 67 6 = (67 : ℤ) := by decide
  simp only [weightedSum, d1,d2,d3,d4,d5,d6, weight, WangEight.incidenceWeight, Nat.descFactorial_succ]
  have a0 : t+19-1-0=t+18 := by omega
  have a1 : t+19-1-1=t+17 := by omega
  have a2 : t+19-1-2=t+16 := by omega
  have a3 : t+19-1-3=t+15 := by omega
  have a4 : t+19-1-4=t+14 := by omega
  have a5 : t+19-1-5=t+13 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, a0, a1, a2, a3, a4, a5]
  ring_nf
  positivity

private theorem arithHigh1 (t : ℕ) : 0 ≤ weightedSum (t+14) (worst 1 94) := by
  have d1 : worst 1 94 1 = (0 : ℤ) := by decide
  have d2 : worst 1 94 2 = (-21 : ℤ) := by decide
  have d3 : worst 1 94 3 = (-175 : ℤ) := by decide
  have d4 : worst 1 94 4 = (-490 : ℤ) := by decide
  have d5 : worst 1 94 5 = (-252 : ℤ) := by decide
  have d6 : worst 1 94 6 = (94 : ℤ) := by decide
  simp only [weightedSum, d1,d2,d3,d4,d5,d6, weight, WangEight.incidenceWeight, Nat.descFactorial_succ]
  have a0 : t+14-1-0=t+13 := by omega
  have a1 : t+14-1-1=t+12 := by omega
  have a2 : t+14-1-2=t+11 := by omega
  have a3 : t+14-1-3=t+10 := by omega
  have a4 : t+14-1-4=t+9 := by omega
  have a5 : t+14-1-5=t+8 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, a0, a1, a2, a3, a4, a5]
  ring_nf
  positivity

private theorem arithHigh2 (t : ℕ) : 0 ≤ weightedSum (t+11) (worst 2 39) := by
  have d1 : worst 2 39 1 = (0 : ℤ) := by decide
  have d2 : worst 2 39 2 = (0 : ℤ) := by decide
  have d3 : worst 2 39 3 = (-35 : ℤ) := by decide
  have d4 : worst 2 39 4 = (-105 : ℤ) := by decide
  have d5 : worst 2 39 5 = (-63 : ℤ) := by decide
  have d6 : worst 2 39 6 = (39 : ℤ) := by decide
  simp only [weightedSum, d1,d2,d3,d4,d5,d6, weight, WangEight.incidenceWeight, Nat.descFactorial_succ]
  have a0 : t+11-1-0=t+10 := by omega
  have a1 : t+11-1-1=t+9 := by omega
  have a2 : t+11-1-2=t+8 := by omega
  have a3 : t+11-1-3=t+7 := by omega
  have a4 : t+11-1-4=t+6 := by omega
  have a5 : t+11-1-5=t+5 := by omega
  norm_num [Nat.descFactorial_succ, Nat.factorial, a0, a1, a2, a3, a4, a5]
  ring_nf
  positivity

theorem weightedSum_mono (m : ℕ) (f g : ℕ → ℤ) (h : ∀ j, 1 ≤ j → j ≤ 6 → f j ≤ g j) :
    weightedSum m f ≤ weightedSum m g := by
  have row (j : ℕ) (h1 : 1 ≤ j) (h6 : j ≤ 6) : weight m j*f j ≤ weight m j*g j :=
    mul_le_mul_of_nonneg_left (h j h1 h6) (Int.natCast_nonneg _)
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (row 1 (by decide) (by decide)) (row 2 (by decide) (by decide)))
    (row 3 (by decide) (by decide))) (row 4 (by decide) (by decide)))
    (row 5 (by decide) (by decide))) (row 6 (by decide) (by decide))

private theorem nonneg_of_top (b : Fin 3) (m top : ℕ) (h : ℤ) (x : Shape)
    (ht : top ≤ topTotal b (omitOffsets x h)) (ha : 0 ≤ weightedSum m (worst b top)) :
    0 ≤ localMargin b h (shapeList x) m := by
  have lows (j : ℕ) (hj : j<6) : worst b top j ≤ signedDeficit b h (shapeList x) j := by
    rw [worst, if_neg (show j ≠ 6 by omega)]
    exact signed_lower_bound b h (shapeList x) j
  have hi : worst b top 6 ≤ signedDeficit b h (shapeList x) 6 := by
    rw [signedDeficit_six, worst, if_pos rfl]
    exact_mod_cast ht
  apply ha.trans (weightedSum_mono m _ _ _)
  intro j _ hj
  rcases lt_or_eq_of_le hj with hl | rfl
  · exact lows j hl
  · exact hi

def startAny (b : Fin 3) : ℕ := if b=0 then 56 else if b=1 then 47 else 31
theorem nonnegAny (b : Fin 3) (m : ℕ) (h : ℤ) (x : Shape) (hm : startAny b ≤ m)
    (ht : topTotal b (omitOffsets x h) ≠ 0) : 0 ≤ localMargin b h (shapeList x) m := by
  apply nonneg_of_top b m (positiveCost b) h x
  · exact positiveCost_le_topTotal b _ ht
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm]
    fin_cases b
    · exact arithAny0 t
    · exact arithAny1 t
    · exact arithAny2 t

def startHigh (b : Fin 3) : ℕ := if b=0 then 19 else if b=1 then 14 else 11
def highCost (b : Fin 3) : ℕ := if b=0 then 67 else if b=1 then 94 else 39
theorem nonnegHigh (b : Fin 3) (m : ℕ) (h : ℤ) (x : Shape) (hm : startHigh b ≤ m)
    (ht : highCost b ≤ topTotal b (omitOffsets x h)) : 0 ≤ localMargin b h (shapeList x) m := by
  apply nonneg_of_top b m (highCost b) h x
  · exact ht
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm]
    fin_cases b
    · exact arithHigh0 t
    · exact arithHigh1 t
    · exact arithHigh2 t

end WangEight.Odd
