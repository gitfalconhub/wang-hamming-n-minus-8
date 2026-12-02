import WangEight.OddFiveSector
import WangEight.OddFiveArithmetic

namespace WangEight.Odd.Five

private theorem coeff_eq (a c d t : ℤ) :
    decide (Coefficients a c d t) = Arithmetic.coeff a c d t := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Arithmetic.coeff]
  exact ⟨fun h => ⟨h.constant,h.linear,h.quadratic⟩, fun h=>⟨h.1,h.2.1,h.2.2⟩⟩

theorem certify_eq_arithmetic (a c d : ℤ) (five four : Option ℕ) :
    certify a c d five four=Arithmetic.certify a c d five four := by
  have e : Arithmetic.coeff = (fun a c d t => decide (Coefficients a c d t)) :=
    funext (fun a => funext (fun c=>funext (fun d=>funext (fun t=>(coeff_eq a c d t).symm))))
  unfold Arithmetic.certify certify
  rw [e]; rfl

def laneValue (blob i : ℕ) : ℤ := (((blob >>> (16*i))%65536:ℕ):ℤ)

theorem certify_sound (p : Shape) (z : Fin 2) (five four : Option ℕ)
    (binary : ∀ k,p k=0 ∨ p k=1)
    (test : certify (cheap (decodeH p) (decodeX p (z.val:ℤ)) 3)
      (cheap (decodeH p) (decodeX p (z.val:ℤ)) 4) (cheap (decodeH p) (decodeX p (z.val:ℤ)) 5) five four=true)
    (i : ℕ) (hi : i<128)
    (h5 : ∀v, five=some v → 2289-laneValue v i =
      fine (decodeH (addHigh p (Middle.binaryDigits i))) (decodeX (addHigh p (Middle.binaryDigits i)) (z.val:ℤ)) 5)
    (h4 : ∀v, four=some v → 2415-laneValue v i =
      fine (decodeH (addHigh p (Middle.binaryDigits i))) (decodeX (addHigh p (Middle.binaryDigits i)) (z.val:ℤ)) 4) :
    checkResidues (addHigh p (Middle.binaryDigits i)) z=true := by
  let H := decodeH (addHigh p (Middle.binaryDigits i))
  let X := decodeX (addHigh p (Middle.binaryDigits i)) (z.val:ℤ)
  have one := List.all_eq_true.mp test i (List.mem_range.mpr hi)
  have top := topLane_eq p i hi binary
  unfold checkResidues stages
  simp only [top,orientation_bits]
  cases five with
  | none =>
    simp only [Bool.or_false] at one
    simp only [Bool.or_eq_true] at one ⊢
    exact one.elim Or.inl (fun h=>Or.inr (Or.inl h))
  | some s =>
    have hh := h5 s rfl
    change 2289-(((s >>> (16*i))%65536 : ℕ):ℤ) = _ at hh
    cases four with
    | none =>
      simp only [Bool.or_false, hh, Bool.or_eq_true] at one
      simp only [Bool.or_eq_true]
      rcases one with (a|b)|c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
    | some r =>
      have hr := h4 r rfl
      change 2415-(((r >>> (16*i))%65536 : ℕ):ℤ) = _ at hr
      simp only [hh,hr,Bool.or_eq_true] at one
      simp only [Bool.or_eq_true]
      rcases one with (a|b)|(c|d)
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr d))

end WangEight.Odd.Five
