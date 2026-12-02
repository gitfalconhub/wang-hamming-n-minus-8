import WangEight.EvenRows

namespace WangEight.Even

def shortWorst (b : Fin 3) (high : Bool) (j : ℕ) : ℤ :=
  if j=6 then (if high then shortBudget b+1 else (topGain b:ℤ))
  else if j=5 ∧ high=false then fifthFloor b else -(Nat.choose 7 j : ℤ)*lossCap b j

private theorem ar0_false (t : ℕ) : 0 ≤ weightedSum (t+30) (shortWorst 0 false) := by
  have d1 : shortWorst 0 false 1 = (-7 : ℤ) := by decide
  have d2 : shortWorst 0 false 2 = (-21 : ℤ) := by decide
  have d3 : shortWorst 0 false 3 = (-140 : ℤ) := by decide
  have d4 : shortWorst 0 false 4 = (-280 : ℤ) := by decide
  have d5 : shortWorst 0 false 5 = (-8 : ℤ) := by decide
  have d6 : shortWorst 0 false 6 = (5 : ℤ) := by decide
  simp only [weightedSum,d1,d2,d3,d4,d5,d6,weight,Nat.descFactorial_succ]
  have a1 : t+30-1-0=t+29 := by omega
  have a2 : t+30-1-1=t+28 := by omega
  have a3 : t+30-1-2=t+27 := by omega
  have a4 : t+30-1-3=t+26 := by omega
  have a5 : t+30-1-4=t+25 := by omega
  have a6 : t+30-1-5=t+24 := by omega
  norm_num [Nat.descFactorial_succ,Nat.factorial,a1,a2,a3,a4,a5,a6]
  ring_nf
  positivity

private theorem ar0_true (t : ℕ) : 0 ≤ weightedSum (t+30) (shortWorst 0 true) := by
  have d1 : shortWorst 0 true 1 = (-7 : ℤ) := by decide
  have d2 : shortWorst 0 true 2 = (-21 : ℤ) := by decide
  have d3 : shortWorst 0 true 3 = (-140 : ℤ) := by decide
  have d4 : shortWorst 0 true 4 = (-280 : ℤ) := by decide
  have d5 : shortWorst 0 true 5 = (-210 : ℤ) := by decide
  have d6 : shortWorst 0 true 6 = (20 : ℤ) := by decide
  simp only [weightedSum,d1,d2,d3,d4,d5,d6,weight,Nat.descFactorial_succ]
  have a1 : t+30-1-0=t+29 := by omega
  have a2 : t+30-1-1=t+28 := by omega
  have a3 : t+30-1-2=t+27 := by omega
  have a4 : t+30-1-3=t+26 := by omega
  have a5 : t+30-1-4=t+25 := by omega
  have a6 : t+30-1-5=t+24 := by omega
  norm_num [Nat.descFactorial_succ,Nat.factorial,a1,a2,a3,a4,a5,a6]
  ring_nf
  positivity

private theorem ar1_false (t : ℕ) : 0 ≤ weightedSum (t+26) (shortWorst 1 false) := by
  have d1 : shortWorst 1 false 1 = (0 : ℤ) := by decide
  have d2 : shortWorst 1 false 2 = (-21 : ℤ) := by decide
  have d3 : shortWorst 1 false 3 = (-140 : ℤ) := by decide
  have d4 : shortWorst 1 false 4 = (-420 : ℤ) := by decide
  have d5 : shortWorst 1 false 5 = (0 : ℤ) := by decide
  have d6 : shortWorst 1 false 6 = (9 : ℤ) := by decide
  simp only [weightedSum,d1,d2,d3,d4,d5,d6,weight,Nat.descFactorial_succ]
  have a1 : t+26-1-0=t+25 := by omega
  have a2 : t+26-1-1=t+24 := by omega
  have a3 : t+26-1-2=t+23 := by omega
  have a4 : t+26-1-3=t+22 := by omega
  have a5 : t+26-1-4=t+21 := by omega
  have a6 : t+26-1-5=t+20 := by omega
  norm_num [Nat.descFactorial_succ,Nat.factorial,a1,a2,a3,a4,a5,a6]
  ring_nf
  positivity

private theorem ar1_true (t : ℕ) : 0 ≤ weightedSum (t+26) (shortWorst 1 true) := by
  have d1 : shortWorst 1 true 1 = (0 : ℤ) := by decide
  have d2 : shortWorst 1 true 2 = (-21 : ℤ) := by decide
  have d3 : shortWorst 1 true 3 = (-140 : ℤ) := by decide
  have d4 : shortWorst 1 true 4 = (-420 : ℤ) := by decide
  have d5 : shortWorst 1 true 5 = (-315 : ℤ) := by decide
  have d6 : shortWorst 1 true 6 = (36 : ℤ) := by decide
  simp only [weightedSum,d1,d2,d3,d4,d5,d6,weight,Nat.descFactorial_succ]
  have a1 : t+26-1-0=t+25 := by omega
  have a2 : t+26-1-1=t+24 := by omega
  have a3 : t+26-1-2=t+23 := by omega
  have a4 : t+26-1-3=t+22 := by omega
  have a5 : t+26-1-4=t+21 := by omega
  have a6 : t+26-1-5=t+20 := by omega
  norm_num [Nat.descFactorial_succ,Nat.factorial,a1,a2,a3,a4,a5,a6]
  ring_nf
  positivity

private theorem ar2_false (t : ℕ) : 0 ≤ weightedSum (t+19) (shortWorst 2 false) := by
  have d1 : shortWorst 2 false 1 = (0 : ℤ) := by decide
  have d2 : shortWorst 2 false 2 = (0 : ℤ) := by decide
  have d3 : shortWorst 2 false 3 = (-35 : ℤ) := by decide
  have d4 : shortWorst 2 false 4 = (-140 : ℤ) := by decide
  have d5 : shortWorst 2 false 5 = (0 : ℤ) := by decide
  have d6 : shortWorst 2 false 6 = (5 : ℤ) := by decide
  simp only [weightedSum,d1,d2,d3,d4,d5,d6,weight,Nat.descFactorial_succ]
  have a1 : t+19-1-0=t+18 := by omega
  have a2 : t+19-1-1=t+17 := by omega
  have a3 : t+19-1-2=t+16 := by omega
  have a4 : t+19-1-3=t+15 := by omega
  have a5 : t+19-1-4=t+14 := by omega
  have a6 : t+19-1-5=t+13 := by omega
  norm_num [Nat.descFactorial_succ,Nat.factorial,a1,a2,a3,a4,a5,a6]
  ring_nf
  positivity

private theorem ar2_true (t : ℕ) : 0 ≤ weightedSum (t+19) (shortWorst 2 true) := by
  have d1 : shortWorst 2 true 1 = (0 : ℤ) := by decide
  have d2 : shortWorst 2 true 2 = (0 : ℤ) := by decide
  have d3 : shortWorst 2 true 3 = (-35 : ℤ) := by decide
  have d4 : shortWorst 2 true 4 = (-140 : ℤ) := by decide
  have d5 : shortWorst 2 true 5 = (-105 : ℤ) := by decide
  have d6 : shortWorst 2 true 6 = (20 : ℤ) := by decide
  simp only [weightedSum,d1,d2,d3,d4,d5,d6,weight,Nat.descFactorial_succ]
  have a1 : t+19-1-0=t+18 := by omega
  have a2 : t+19-1-1=t+17 := by omega
  have a3 : t+19-1-2=t+16 := by omega
  have a4 : t+19-1-3=t+15 := by omega
  have a5 : t+19-1-4=t+14 := by omega
  have a6 : t+19-1-5=t+13 := by omega
  norm_num [Nat.descFactorial_succ,Nat.factorial,a1,a2,a3,a4,a5,a6]
  ring_nf
  positivity


private theorem shape_of_seven (xs : List ℤ) (hl : xs.length=7) :
    ∃ x : Shape, shapeList x = xs := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_length_pos (l:=xs) (by omega)
  obtain ⟨c,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨d,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨e,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨f,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨g,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨k,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)

  have ht : t=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
  subst t
  exact ⟨![a,c,d,e,f,g,k], rfl⟩

theorem short_local_of_check (b : Fin 3) (cert : (sparseRows b 7 (shortBudget b)).all (checkRow b) = true) (h : ℤ) (xs : List ℤ) (hx : xs.length=7)
    (m : ℕ) (hm : shortBase b ≤ m) : 0 ≤ localMargin b h xs m := by
  obtain ⟨x,rfl⟩ := shape_of_seven xs hx
  obtain hz | hp := top_gain_signed b h (shapeList x)
  · simp [localMargin,weightedSum,fixed_zero b h _ hx hz]
  · let high := decide (shortBudget b < signedDeficit b h (shapeList x) 6)
    have actual (j : ℕ) (hj : j≤6) : shortWorst b high j ≤ signedDeficit b h (shapeList x) j := by
      by_cases h6 : j=6
      · rw [h6]
        cases e : high
        · exact hp
        · change shortBudget b + 1 ≤ signedDeficit b h (shapeList x) 6
          have eq : shortBudget b < signedDeficit b h (shapeList x) 6 := of_decide_eq_true e
          omega
      · simp only [shortWorst,if_neg h6]
        split
        · rename_i hj'
          obtain ⟨rfl,ef⟩ := hj'
          exact sparse_fifth_of_check b cert h x (by simpa [high] using ef)
        · simpa [hx] using signed_lower_bound b h (shapeList x) j (by omega)
    have wn (j : ℕ) : 0 ≤ weight m j := by unfold weight; positivity
    have ar : 0 ≤ weightedSum m (shortWorst b high) := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hm
      rw [ht,Nat.add_comm]
      fin_cases b <;> cases high
      · exact ar0_false t
      · exact ar0_true t
      · exact ar1_false t
      · exact ar1_true t
      · exact ar2_false t
      · exact ar2_true t
    apply ar.trans
    unfold localMargin weightedSum
    gcongr <;> first | exact actual _ (by decide) | exact wn _

end WangEight.Even
