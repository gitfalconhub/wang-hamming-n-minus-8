import WangEight.OddBridgeDefs
import WangEight.OddFixed

namespace WangEight.Odd
open WangEight.Physical (Limits)

theorem physical_of_fixedChecks (b : Fin 3) {m h x} (hm : 7≤m) (lim : Limits m h x)
    (cap : capChecks b) (hc : fixedChecks b m) : 0 ≤ localMargin b h (shapeList x) m := by
  let p := parities (omitOffsets x h)
  obtain ⟨a,c,d,f,g,j,k,hp⟩ := bits7_surjective p (by intro i; unfold p parities; omega)
  have ze : x 0 % 2 = 0 ∨ x 0 % 2 = 1 := by omega
  apply sector_sound b hm lim cap
  change sector b m p (x 0%2) = true
  rw [←hp]
  rcases ze with z|z
  · rw [z, ←show (false.toNat : ℤ)=0 by decide]
    exact hc a c d f g j k false
  · rw [z, ←show (true.toNat : ℤ)=1 by decide]
    exact hc a c d f g j k true

end WangEight.Odd
