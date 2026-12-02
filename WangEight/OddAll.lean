import WangEight.Assembly
import WangEight.OddBridgeSound
import WangEight.OddMiddleComplete0
import WangEight.OddMiddleComplete1
import WangEight.OddFiveComplete
import WangEight.OddFloorComplete0_11
import WangEight.OddFloorComplete0_12
import WangEight.OddBridge0_13
import WangEight.OddBridge0_14
import WangEight.OddBridge0_15
import WangEight.OddBridge0_16
import WangEight.OddBridge0_17
import WangEight.OddBridge0_18
import WangEight.OddFloorComplete1_11
import WangEight.OddFloorComplete1_12
import WangEight.OddBridge1_13

namespace WangEight
open Words WangEight.Odd

/-- The three odd-length band comparisons, including every intermediate half-length. -/
theorem odd_all_bands (b : Fin 3) {m h x} (hm : 11≤m) (lim : Physical.Limits m h x) :
    0≤Odd.localMargin b h (shapeList x) m := by
  fin_cases b
  · by_cases large : 19≤m
    · exact Odd.Middle.local_0 _ _ _ lim.positiveOrientation large
    have upper : m≤18 := by omega
    interval_cases m
    · exact physical_of_digits 0 (by decide) lim capChecks0 digits_0_11
    · exact physical_of_digits 0 (by decide) lim capChecks0 digits_0_12
    · exact physical_of_fixedChecks 0 (by decide) lim capChecks0 fixed_0_13
    · exact physical_of_fixedChecks 0 (by decide) lim capChecks0 fixed_0_14
    · exact physical_of_fixedChecks 0 (by decide) lim capChecks0 fixed_0_15
    · exact physical_of_fixedChecks 0 (by decide) lim capChecks0 fixed_0_16
    · exact physical_of_fixedChecks 0 (by decide) lim capChecks0 fixed_0_17
    · exact physical_of_fixedChecks 0 (by decide) lim capChecks0 fixed_0_18
  · by_cases large : 14≤m
    · exact Odd.Middle.local_1 _ _ _ lim.positiveOrientation large
    have upper : m≤13 := by omega
    interval_cases m
    · exact physical_of_digits 1 (by decide) lim capChecks1 digits_1_11
    · exact physical_of_digits 1 (by decide) lim capChecks1 digits_1_12
    · exact physical_of_fixedChecks 1 (by decide) lim capChecks1 fixed_1_13
  · exact Odd.Five.local_from_eleven _ _ _ lim.positiveOrientation hm

theorem wang_odd_from_eleven {m d : ℕ} (hm : 11≤m) (hd : 2*d<2*m+1) (y : Word (2*m+1)) :
    volume (2*m+1) (2*m+1-8) d y ≤ volume (2*m+1) (2*m+1-8) d (ones _) :=
  odd_of_physical (by omega) hd y (fun b _ _ lim=>odd_all_bands b hm lim)

end WangEight
