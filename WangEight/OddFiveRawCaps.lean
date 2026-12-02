import WangEight.OddPackedMasks

namespace WangEight.Odd.Five

def rawCaps (j : ℕ) (p z : ℕ) : ℕ :=
  (groups.zipWith (fun g mask =>
    groupCell 2 j (Packed.digits p) (z:ℤ) g false*(Packed.unitMask-mask)+
    groupCell 2 j (Packed.digits p) (z:ℤ) g true*mask) Packed.maskData).sum

end WangEight.Odd.Five
