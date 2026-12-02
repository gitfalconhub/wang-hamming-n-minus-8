import WangEight.OddPackedMasks

namespace WangEight.Odd.Packed
open WangEight.ResidueLanes
set_option maxRecDepth 50000

def caps (b : Fin 3) (j : ℕ) (p : Shape) (z : ℤ) : ℕ :=
  (groups.zipWith (fun g mask =>
    groupCell b j p z g false*(unitMask-mask)+groupCell b j p z g true*mask) maskData).sum

end WangEight.Odd.Packed
