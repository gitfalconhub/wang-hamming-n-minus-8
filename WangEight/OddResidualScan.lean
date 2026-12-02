import WangEight.OddFixed
import WangEight.OddMidRows

namespace WangEight.Odd
open WangEight.Physical (Limits)

/-- Use the modulo-four upper bound when it already proves the margin.
Only the remaining residue classes need exact integer offsets and translations. -/
def fourSector (b : Fin 3) (m : ℕ) (r : Shape) (e : ℤ) : Bool :=
  if Middle.fixedPasses b m r e then true else
    let s := setup b m (parities r) e
    let choices := (shapeList r).map (fun u => (offsetBox m).filter (fun v => v%4=u))
    budgetScan (charge b) choices (lossBudget m s) (onShape (fixedRow b m s e))

theorem fourSector_sound (b : Fin 3) {m h x} (hm : 7≤m) (lim : Limits m h x)
    (tests : capChecks b) (pass : fourSector b m (modShape (omitOffsets x h)) (x 0%2) = true) :
    0≤localMargin b h (shapeList x) m := by
  let w := omitOffsets x h
  let r := modShape w
  let e := x 0%2
  have hp : parities r = parities w := by
    funext i
    unfold parities
    change w i%4%2=w i%2
    omega
  by_cases zero : topTotal b w=0
  · exact nonnegZero b h x m hm lim.positiveOrientation zero
  change fourSector b m r e=true at pass
  unfold fourSector at pass
  split at pass
  · exact Middle.fixed_of_passes b h x m tests zero (by assumption)
  · rw [hp] at pass
    let s := setup b m (parities w) e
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
    have each (i : Fin 7) : w i ∈ (offsetBox m).filter (fun v => decide (v%4=r i)) :=
      List.mem_filter.mpr ⟨actual_coordinate lim i,by simp [r,modShape]⟩
    have mem : List.Forall₂ (fun v opts => v∈opts) (shapeList w)
        ((shapeList r).map (fun u => (offsetBox m).filter (fun v => v%4=u))) :=
      .cons (each 0) (.cons (each 1) (.cons (each 2) (.cons (each 3) (.cons (each 4) (.cons (each 5) (.cons (each 6) .nil))))))
    have cell := budgetScan_sound (charge b) mem (by rwa [charge_shape]) (onShape (fixedRow b m s e)) pass
    apply fixedRow_sound b hm lim tests
    simpa only [onShape_list] using cell

end WangEight.Odd
