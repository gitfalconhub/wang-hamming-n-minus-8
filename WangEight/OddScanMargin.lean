import WangEight.OddScanParity
import WangEight.OddFast
import WangEight.OddLarge

namespace WangEight.Odd
open WangEight.Physical (Limits)

/-- Evaluate the actual weighted margin only on translations which survived
the earlier envelopes. The size-six subtotal is known from the omitted offsets. -/
def exactAt (b : Fin 3) (m : ℕ) (w : Shape) (h : ℤ) (x : Shape) : Bool :=
  decide (0 ≤ weightedSum m (fun j =>
    if j=6 then (topTotal b w : ℤ) else fastD b h (shapeList x) j))

theorem exactAt_sound (b : Fin 3) (m : ℕ) (h : ℤ) (x : Shape)
    (hc : exactAt b m (omitOffsets x h) h x = true) : 0 ≤ localMargin b h (shapeList x) m := by
  unfold exactAt at hc
  rw [decide_eq_true_eq] at hc
  simpa only [localMargin, weightedSum, if_true, if_neg (show (1:ℕ) ≠ 6 by decide), if_neg (show (2:ℕ) ≠ 6 by decide), if_neg (show (3:ℕ) ≠ 6 by decide), if_neg (show (4:ℕ) ≠ 6 by decide), if_neg (show (5:ℕ) ≠ 6 by decide), signedDeficit_six,
    signed_eq_fast b h (shapeList x) 1 (by decide),
    signed_eq_fast b h (shapeList x) 2 (by decide), signed_eq_fast b h (shapeList x) 3 (by decide),
    signed_eq_fast b h (shapeList x) 4 (by decide), signed_eq_fast b h (shapeList x) 5 (by decide)] using hc

def exactShiftRow (b : Fin 3) (m : ℕ) (w : Shape) (par : ℤ) :=
  checkShifts m w (fun h x => if x 0 % 2 = par then exactAt b m w h x else true)

theorem of_exactShiftRow (b : Fin 3) {m h x} (lim : Limits m h x)
    (hc : exactShiftRow b m (omitOffsets x h) (x 0%2) = true) : 0 ≤ localMargin b h (shapeList x) m := by
  apply exactAt_sound
  have result := actual_shift_row lim _ hc
  simpa using result

end WangEight.Odd
