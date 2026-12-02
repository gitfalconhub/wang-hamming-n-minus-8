import WangEight.OddStage
import WangEight.OddCompleteLarge

namespace WangEight.Odd
open WangEight.Physical (Limits)

private theorem rankGain_nonneg (b : Fin 3) (j : ℕ) (tags : List Entry) (h : ℤ) (x : Shape) :
    0≤rankGain b j tags h x := List.sum_nonneg (fun u hu => by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
  exact Int.natCast_nonneg _)

theorem high_credit (b : Fin 3) {m h x} (tests : capChecks b)
    (hc : 0≤(setup b m (parities (omitOffsets x h)) (x 0%2)).credit +
      weight m 6 * fastTop b (omitOffsets x h)) : 0 ≤ localMargin b h (shapeList x) m := by
  have bound := stage_credit_bound b m h x tests
  exact (add_nonneg (add_nonneg hc (mul_nonneg (Int.natCast_nonneg _) (rankGain_nonneg ..)))
    (mul_nonneg (Int.natCast_nonneg _) (rankGain_nonneg ..))).trans bound

theorem fixedRow_sound (b : Fin 3) {m h x} (hm : 7≤m) (lim : Limits m h x) (tests : capChecks b)
    (pass : fixedRow b m (setup b m (parities (omitOffsets x h)) (x 0%2)) (x 0%2) (omitOffsets x h) = true) :
    0≤localMargin b h (shapeList x) m := by
  let w := omitOffsets x h
  let e := x 0%2
  let s := setup b m (parities w) e
  let y := decodeX w e
  have hpos := lim.positiveOrientation
  have hdec : decodeH w=h := decodeH_omit x h
  by_cases zero : fastTop b w = 0
  · exact nonnegZero b h x m hm hpos ((fastTop_eq b w).symm.trans zero)
  change fixedRow b m s e w=true at pass
  simp only [fixedRow,hdec,if_neg (by omega : ¬h<0),if_neg zero] at pass
  have bound := stage_credit_bound b m h x tests
  change s.credit+weight m 6*(fastTop b w)+weight m 5*rankGain b 5 s.fifth h y+
    weight m 4*rankGain b 4 s.fourth h y ≤ _ at bound
  split at pass
  · rename_i gg
    have five := accumulateUntil_sound _ _ _ _ (fun _ _ => Int.natCast_nonneg _) (Int.natCast_nonneg _) gg
    exact (add_nonneg five (mul_nonneg (Int.natCast_nonneg _) (rankGain_nonneg ..))).trans bound
  · split at pass
    · rename_i gg
      have four := accumulateUntil_sound _ _ _ _ (fun _ _ => Int.natCast_nonneg _) (Int.natCast_nonneg _) gg
      exact four.trans bound
    · exact of_exactShiftRow b lim pass

theorem sector_sound (b : Fin 3) {m h x} (hm : 7≤m) (lim : Limits m h x) (tests : capChecks b)
    (scan : sector b m (parities (omitOffsets x h)) (x 0%2)=true) :
    0 ≤ localMargin b h (shapeList x) m := by
  let w := omitOffsets x h
  let e := x 0 % 2
  let p := parities w
  let s := setup b m p e
  by_cases early : 0≤s.credit+weight m 6 * fastTop b w
  · exact high_credit b tests early
  have pos : 0 < weight m 6 := by
    apply Int.natCast_pos.mpr
    apply Nat.mul_pos (Nat.factorial_pos _)
    exact Nat.descFactorial_pos.mpr (by omega)
  have bound : topTotal b w ≤ lossBudget m s := by
    rw [fastTop_eq] at early
    have hmul : (topTotal b w : ℤ)*weight m 6 ≤ -s.credit-1 := by rw [mul_comm]; omega
    have hdiv := Int.le_ediv_of_mul_le pos hmul
    unfold lossBudget
    omega
  apply fixedRow_sound b hm lim tests
  exact parity_scan_sound b _ _ w (actual_coordinate lim) bound (fixedRow b m s e) scan

end WangEight.Odd
