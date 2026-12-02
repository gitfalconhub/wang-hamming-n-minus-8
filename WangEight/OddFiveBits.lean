import WangEight.OddResidueWalsh
import WangEight.OddFiveModProof
import WangEight.OddBinary

namespace WangEight.Odd.Five
open WangEight.Odd

/-- Binary-indexed version of the width-five residue table. -/
def sectors : Prop :=
  ∀ a c d e f g k : Bool, ∀ A C D E F G K : Bool, ∀ z : Fin 2,
    checkResidues (addHigh (bits7 a c d e f g k) (bits7 A C D E F G K)) z=true

theorem allRows_of_sectors (tab : sectors) : allRows := by
  intro a c d e f g k z
  let w := residues a c d e f g k
  let l : Shape := fun i => w i%2
  let u : Shape := fun i => w i/2
  have wb (i : Fin 7) : 0≤w i ∧ w i<4 := by
    change 0≤((![a,c,d,e,f,g,k] i).val:ℤ) ∧ ((![a,c,d,e,f,g,k] i).val:ℤ)<4
    have hi := (![a,c,d,e,f,g,k] i).isLt; omega
  have wl (i : Fin 7) : l i=0 ∨ l i=1 := by dsimp [l]; omega
  have wu (i : Fin 7) : u i=0 ∨ u i=1 := by have := wb i; dsimp [u]; omega
  obtain ⟨a,c,d,e,f,g,k,hl⟩ := bits7_surjective l wl
  obtain ⟨A,C,D,E,F,G,K,hu⟩ := bits7_surjective u wu
  have eq : addHigh l u=w := by funext i; dsimp [addHigh,l,u]; omega
  have good := tab a c d e f g k A C D E F G K z
  rw [hl,hu,eq] at good
  exact good

theorem minimum_high (low high : Shape) (hl : ∀ i,low i=0 ∨ low i=1)
    (ht : ∀i,high i=0 ∨ high i=1) :
    minimumCost (addHigh low high) = 6*((shapeList high).map Int.toNat).sum := by
  have single (i : Fin 7) : smallCost (low i+2*high i)=6*(high i).toNat := by
    rcases hl i with h|h <;> rcases ht i with t|t <;> rw [h,t] <;> decide
  simp [minimumCost,shapeList,addHigh,single,Nat.mul_add]

end WangEight.Odd.Five
