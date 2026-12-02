import WangEight.OddFiveBits
import WangEight.OddMidBits

namespace WangEight.Odd.Five

/-- The positive upper-bit count controls the order-six contribution. -/
def topBlob : ℕ := 0xaa491e91e79891e79879861291e79879861279861261248c91e79879861279861261248c79861261248c61248c48c30691e79879861279861261248c79861261248c61248c48c30679861261248c61248c48c30661248c48c30648c306306180

def laneTop (i : ℕ) : ℕ := (topBlob >>> (6*i))%64

set_option maxHeartbeats 0 in
private theorem topCells : ∀ i : Fin 128, laneTop i.val =
    6*((shapeList (Middle.binaryDigits i.val)).map Int.toNat).sum := by decide +kernel

theorem topLane_eq (p : Shape) (i : ℕ) (hi : i<128) (binary : ∀ k, p k=0 ∨ p k=1) :
    minimumCost (addHigh p (Middle.binaryDigits i))=laneTop i :=
  (minimum_high p _ binary (fun k=>by unfold Middle.binaryDigits; omega)).trans (topCells ⟨i,hi⟩).symm

theorem orientation_bits (low high : Shape) (z : ℤ) (j : ℕ) :
    cheap (decodeH (addHigh low high)) (decodeX (addHigh low high) z) j =
    cheap (decodeH low) (decodeX low z) j := by
  have h : decodeH (addHigh low high)%2=decodeH low%2 := by
    have := decodeH_high low high; omega
  have x (i : Fin 7) : decodeX (addHigh low high) z i%2=decodeX low z i%2 := by
    have := decodeX_high low high z i; omega
  simp [cheap,cachedCap,capIndex,shapeList,h,x]

/-- An absent refinement means the earlier inequality is sufficient in every lane. -/
def certify (a c d : ℤ) (five four : Option ℕ) : Bool :=
  (List.range 128).all fun i =>
    let t := laneTop i
    t==0 || decide (Coefficients a c d t) ||
    match five with
    | none => false
    | some five =>
      let d' : ℤ := 2289-(((five >>> (16*i))%65536:ℕ):ℤ)
      decide (Coefficients a c d' t) ||
      match four with
      | none => false
      | some four =>
        let c' : ℤ := 2415-(((four >>> (16*i))%65536:ℕ):ℤ)
        decide (Coefficients a c' d' t)

end WangEight.Odd.Five
