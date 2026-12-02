import WangEight.OddMidFinite

namespace WangEight.Odd.Middle

def binaryDigits (i : ℕ) : Shape := fun k => (((i >>> k.val) % 2 : ℕ) : ℤ)

def codeBits (a c d e f g k : Bool) : ℕ :=
  a.toNat+2*(c.toNat+2*(d.toNat+2*(e.toNat+2*(f.toNat+2*(g.toNat+2*k.toNat)))))

set_option maxHeartbeats 0 in
private theorem codes : ∀ a c d e f g k : Bool, codeBits a c d e f g k<128 ∧
    ∀ i : Fin 7, binaryDigits (codeBits a c d e f g k) i=bits7 a c d e f g k i := by decide +kernel

theorem digits_bits (a c d e f g k : Bool) :
    binaryDigits (codeBits a c d e f g k)=bits7 a c d e f g k := funext (codes a c d e f g k).2

theorem codeBits_lt (a c d e f g k : Bool) : codeBits a c d e f g k<128 := (codes a c d e f g k).1

theorem bits7_bounds (a c d e f g k : Bool) (i : Fin 7) :
    bits7 a c d e f g k i=0 ∨ bits7 a c d e f g k i=1 := by
  unfold bits7
  cases ![a,c,d,e,f,g,k] i <;> decide

def floorAt (b : Fin 3) (i : ℕ) : ℕ := positiveMinimum b (combined (fun _=>0) (binaryDigits i))

theorem floorAt_eq (b : Fin 3) (p : Shape) (i : ℕ) (binary : ∀ k, p k=0 ∨ p k=1) :
    floorAt b i = positiveMinimum b (combined p (binaryDigits i)) := by
  have point (k : Fin 7) : minimumCharge b (0+2*binaryDigits i k) =
      minimumCharge b (p k+2*binaryDigits i k) := by
    have t : binaryDigits i k=0 ∨ binaryDigits i k=1 := by unfold binaryDigits; omega
    rcases binary k with h|h <;> rcases t with ht|ht <;> simp [h,ht,minimumCharge]
  have eq : residueCost b (combined (fun _=>0) (binaryDigits i)) =
      residueCost b (combined p (binaryDigits i)) := by
    simp only [residueCost,combined,shapeList,List.map_cons,List.map_nil,point]
  simp only [floorAt,positiveMinimum,eq]

end WangEight.Odd.Middle
