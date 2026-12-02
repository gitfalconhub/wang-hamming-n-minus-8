import WangEight.OddPolynomial

namespace WangEight.Odd

theorem clipped11 (d : ℕ → ℤ) (low : ∀ j, 1≤j → j≤5 → d j≤0)
    (h0 : 0≤weightedSum 11 d) : (terms11 d).all (fun v=>decide (0≤v))=true := by
  norm_num [weightedSum,weight,WangEight.incidenceWeight,Nat.descFactorial_succ,Nat.factorial] at h0
  have h1 := low 1 (by decide) (by decide)
  have h2 := low 2 (by decide) (by decide)
  have h3 := low 3 (by decide) (by decide)
  have h4 := low 4 (by decide) (by decide)
  have h5 := low 5 (by decide) (by decide)
  simp only [terms11,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem clipped14 (d : ℕ → ℤ) (low : ∀ j, 1≤j → j≤5 → d j≤0)
    (h0 : 0≤weightedSum 14 d) : (terms14 d).all (fun v=>decide (0≤v))=true := by
  norm_num [weightedSum,weight,WangEight.incidenceWeight,Nat.descFactorial_succ,Nat.factorial] at h0
  have h1 := low 1 (by decide) (by decide)
  have h2 := low 2 (by decide) (by decide)
  have h3 := low 3 (by decide) (by decide)
  have h4 := low 4 (by decide) (by decide)
  have h5 := low 5 (by decide) (by decide)
  simp only [terms14,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem clipped19 (d : ℕ → ℤ) (low : ∀ j, 1≤j → j≤5 → d j≤0)
    (h0 : 0≤weightedSum 19 d) : (terms19 d).all (fun v=>decide (0≤v))=true := by
  norm_num [weightedSum,weight,WangEight.incidenceWeight,Nat.descFactorial_succ,Nat.factorial] at h0
  have h1 := low 1 (by decide) (by decide)
  have h2 := low 2 (by decide) (by decide)
  have h3 := low 3 (by decide) (by decide)
  have h4 := low 4 (by decide) (by decide)
  have h5 := low 5 (by decide) (by decide)
  simp only [terms19,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq,and_true]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem clipped_future (b : Fin 3) (d : ℕ → ℤ) (m : ℕ) (hm : startHigh b≤m)
    (low : ∀ j,1≤j → j≤5 → d j≤0) (h0 : 0≤weightedSum (startHigh b) d) : 0≤weightedSum m d := by
  apply polyPass_sound b _ _ hm
  fin_cases b
  · exact clipped19 d low h0
  · exact clipped14 d low h0
  · exact clipped11 d low h0

end WangEight.Odd
