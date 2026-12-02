import WangEight.OddFiveTables
import WangEight.OddPackedCaps

namespace WangEight.Odd.Five

/-- Lift a closed lane calculation, together with its checked optional refinements,
to each of its 128 original residue conditions. -/
theorem sector_of_caps (p : Shape) (z : Fin 2) (five four : Option ℕ)
    (binary : ∀ k,p k=0 ∨ p k=1)
    (test : certify (cheap (decodeH p) (decodeX p (z.val:ℤ)) 3)
      (cheap (decodeH p) (decodeX p (z.val:ℤ)) 4) (cheap (decodeH p) (decodeX p (z.val:ℤ)) 5) five four=true)
    (h5 : five=none ∨ five=some (Packed.caps 2 5 p (z.val:ℤ)))
    (h4 : four=none ∨ four=some (Packed.caps 2 4 p (z.val:ℤ)))
    (i : ℕ) (hi : i<128) :
    checkResidues (addHigh p (Packed.digits i)) z=true := by
  apply certify_sound p z five four binary test i hi
  · intro v hv
    rcases h5 with n|s
    · simp [n] at hv
    · rw [s] at hv
      cases Option.some.inj hv
      have l := Packed.fine_lane 2 5 p (z.val:ℤ) hi (by decide) (by decide)
      have w : ((7:ℕ).choose 5 * fastRef 2 5:ℕ)=2289 := by decide
      unfold fine
      rw [w]
      change 2289-(WangEight.ResidueLanes.lane i _:ℤ)=2289-(_ :ℤ)
      rw [l]; rfl
  · intro v hv
    rcases h4 with n|s
    · simp [n] at hv
    · rw [s] at hv
      cases Option.some.inj hv
      have l := Packed.fine_lane 2 4 p (z.val:ℤ) hi (by decide) (by decide)
      have w : ((7:ℕ).choose 4 * fastRef 2 4:ℕ)=2415 := by decide
      unfold fine
      rw [w]
      change 2415-(WangEight.ResidueLanes.lane i _:ℤ)=2415-(_ :ℤ)
      rw [l]; rfl

end WangEight.Odd.Five
