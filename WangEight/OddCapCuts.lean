import WangEight.OddCapCache

namespace WangEight.Odd

def cutCheck (b : Fin 3) (j : ℕ) (a c d : Bool) : Prop :=
  ∀ e f g k : Bool, ∀ h : Fin 2,
  let x := bits7 a c d e f g k
  let cached := cachedCap b (h.val:ℤ) x j
  cached=quickCaps b (h.val:ℤ) x j ∧ cached≤(7:ℕ).choose j * fastRef b.val j + extraCap b j

instance (b : Fin 3) (j : ℕ) (a c d : Bool) : Decidable (cutCheck b j a c d) := by
  unfold cutCheck
  infer_instance

end WangEight.Odd
