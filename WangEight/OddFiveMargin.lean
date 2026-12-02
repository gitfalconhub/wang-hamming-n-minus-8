import WangEight.OddFiveCap

/-! The three coefficient tests in this module cover every `m ≥ 11` at once. -/
namespace WangEight.Odd.Five
open WangEight.Odd

def lowerRow (a c d top : ℤ) : ℕ → ℤ
  | 3 => a | 4 => c | 5 => d | 6 => top | _ => 0

theorem polynomial (a c d top : ℤ) (ht : 0 ≤ top)
    (h0 : 0 ≤ 24*a+48*c+112*d+336*top)
    (h1 : 0 ≤ 6*c+30*d+146*top) (h2 : 0 ≤ 2*d+21*top) (t : ℕ) :
    0 ≤ weightedSum (t+11) (lowerRow a c d top) := by
  have H : 0 ≤ ((t:ℤ)+10)*((t:ℤ)+9)*((24*a+48*c+112*d+336*top) +
      (6*c+30*d+146*top)*(t:ℤ) + (2*d+21*top)*(t:ℤ)^2 + top*(t:ℤ)^3) := by positivity
  have a0 : t+11-1-0=t+10 := by omega
  have a1 : t+11-1-1=t+9 := by omega
  have a2 : t+11-1-2=t+8 := by omega
  have a3 : t+11-1-3=t+7 := by omega
  have a4 : t+11-1-4=t+6 := by omega
  simp only [weightedSum,lowerRow,weight,WangEight.incidenceWeight,Nat.descFactorial_succ]
  norm_num [Nat.descFactorial_succ, Nat.factorial, a0, a1, a2, a3, a4]
  convert H using 1; ring

structure Coefficients (a c d top : ℤ) : Prop where
  constant : 0 ≤ 24*a+48*c+112*d+336*top
  linear : 0 ≤ 6*c+30*d+146*top
  quadratic : 0 ≤ 2*d+21*top

def rowCondition (h : ℤ) (xs : List ℤ) (top : Nat) : Prop :=
  Coefficients (bound h xs 3) (bound h xs 4) (bound h xs 5) top

instance (a c d t : ℤ) : Decidable (Coefficients a c d t) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.1,h.2,h.3⟩⟩

instance (h : ℤ) (xs : List ℤ) (t : ℕ) : Decidable (rowCondition h xs t) :=
  inferInstanceAs (Decidable (Coefficients _ _ _ _))

theorem margin_of_condition (x : Shape) (h q : ℤ) (xs : List ℤ) (m : ℕ) (hm : 11≤m)
    (hx : shapeList x = xs.map (·+2*q)) (ok : rowCondition h xs (topTotal 2 (omitOffsets x h))) :
    0 ≤ localMargin 2 h (shapeList x) m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm]
  apply (polynomial _ _ _ _ (Int.natCast_nonneg _) ok.1 ok.2 ok.3 t).trans
  apply weightedSum_mono
  intro j hj h6
  interval_cases j
  · have z := signed_lower_bound 2 h (shapeList x) 1
    exact z
  · have z := signed_lower_bound 2 h (shapeList x) 2
    exact z
  · rw [hx]; apply bound_le _ _ _ (by decide)
  · rw [hx]; apply bound_le _ _ _ (by decide)
  · rw [hx]; apply bound_le _ _ _ (by decide)
  · rw [signedDeficit_six]; exact le_refl _

end WangEight.Odd.Five
