import WangEight.OddMidLaneProof
import WangEight.OddPackedCaps

namespace WangEight.Odd.Middle

theorem passAt_of_lane (clip : Bool) (b : Fin 3) (m start i : ℕ) (p : Shape) (z credit : ℤ)
    (third fourth fifth : ℕ) (hi : i<128) (bin : ∀ k, p k=0 ∨ p k=1)
    (hs : 3≤start) (he : start≤6) (hc : credit=startCredit clip b m p z start)
    (h3 : start≤3 → third=Packed.caps b 3 p z) (h4 : start≤4 → fourth=Packed.caps b 4 p z)
    (h5 : start≤5 → fifth=Packed.caps b 5 p z)
    (check : lanePass clip b m start i credit third fourth fifth=true) :
    passAt clip m b (combined p (binaryDigits i)) z = true := by
  apply passAt_of_digits _ _ _ _ _ _ _ _ _ _ _ hi bin hs he hc _ _ _ check
  · intro h; rw [h3 h]; exact Packed.fine_lane b 3 p z hi (by decide) (by decide)
  · intro h; rw [h4 h]; exact Packed.fine_lane b 4 p z hi (by decide) (by decide)
  · intro h; rw [h5 h]; exact Packed.fine_lane b 5 p z hi (by decide) (by decide)

def checkOrientation (b : Fin 3) (p : Shape) (z : ℤ) : Prop :=
  ∀ i : Fin 128, passes b (combined p (binaryDigits i.val)) z = true

theorem orientation_of_lanes (b : Fin 3) (p : Shape) (z : ℤ) (bin : ∀ k, p k=0 ∨ p k=1)
    (start : ℕ) (credit : ℤ) (third fourth fifth : ℕ)
    (hs : 3≤start) (he : start≤6) (hc : credit=startCredit true b (startHigh b) p z start)
    (h3 : start≤3 → third=Packed.caps b 3 p z) (h4 : start≤4 → fourth=Packed.caps b 4 p z)
    (h5 : start≤5 → fifth=Packed.caps b 5 p z)
    (check : allLanes true b (startHigh b) start credit third fourth fifth=true) :
    checkOrientation b p z := by
  intro i
  exact passAt_of_lane _ _ _ _ _ _ _ _ _ _ _ i.isLt bin hs he hc h3 h4 h5
    (List.all_eq_true.mp check i.val (List.mem_range.mpr i.isLt))

theorem orientation_of_valid (b : Fin 3) (p : ℕ) (z : ℤ) (c : Candidate)
    (num : valid b p z c)
    (h3 : c.start≤3 → c.third=Packed.caps b 3 (binaryDigits p) z)
    (h4 : c.start≤4 → c.fourth=Packed.caps b 4 (binaryDigits p) z)
    (h5 : c.start≤5 → c.fifth=Packed.caps b 5 (binaryDigits p) z) :
    checkOrientation b (binaryDigits p) z :=
  orientation_of_lanes b _ z (by intro k; unfold binaryDigits; omega) _ _ _ _ _
    num.1 num.2.1 num.2.2.1 h3 h4 h5 num.2.2.2

theorem sectors_of_orientations (b : Fin 3) (rows : ∀ p : Fin 128, ∀ z : Fin 2,
    checkOrientation b (binaryDigits p.val) z.val) : sectors b := by
  intro a c d e f g k A C D E F G K z
  rw [←digits_bits a c d e f g k,←digits_bits A C D E F G K]
  exact rows ⟨_,codeBits_lt a c d e f g k⟩ z ⟨_,codeBits_lt A C D E F G K⟩

end WangEight.Odd.Middle
