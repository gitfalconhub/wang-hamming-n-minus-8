import WangEight.OddRowCore

/-! Closed exact binary-offset cases. Each finite decision is reduced by the Lean kernel. -/
namespace WangEight.Odd

set_option maxRecDepth 200000
set_option maxHeartbeats 1000000000

private theorem row0100000 : rowFacts (bits7 false true false false false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,1,2,2,2,2,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,1,2,2,2,2,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0100001 : rowFacts (bits7 false true false false false false true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,1,2,2,2,2,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,1,2,2,2,2,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0100010 : rowFacts (bits7 false true false false false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 2 (p.val:ℤ) [0,1,2,2,2,3,4] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 2 (([0,1,2,2,2,3,4] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0100011 : rowFacts (bits7 false true false false false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,1,2,2,2,3,3] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,1,2,2,2,3,3] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0100100 : rowFacts (bits7 false true false false true false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,1,2,2,1,0,0] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,1,2,2,1,0,0] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0100101 : rowFacts (bits7 false true false false true false true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0100110 : rowFacts (bits7 false true false false true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,1,2,2,1,1,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,1,2,2,1,1,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0100111 : rowFacts (bits7 false true false false true true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,1,2,2,1,1,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,1,2,2,1,1,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0101000 : rowFacts (bits7 false true false true false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 2 (p.val:ℤ) [0,1,2,3,4,4,4] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 2 (([0,1,2,3,4,4,4] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0101001 : rowFacts (bits7 false true false true false false true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,1,2,3,4,4,3] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,1,2,3,4,4,3] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0101010 : rowFacts (bits7 false true false true false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 3 (p.val:ℤ) [0,1,2,3,4,5,6] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 3 (([0,1,2,3,4,5,6] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0101011 : rowFacts (bits7 false true false true false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 2 (p.val:ℤ) [0,1,2,3,4,5,5] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 2 (([0,1,2,3,4,5,5] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0101100 : rowFacts (bits7 false true false true true false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,1,2,3,3,2,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,1,2,3,3,2,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0101101 : rowFacts (bits7 false true false true true false true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,1,2,3,3,2,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,1,2,3,3,2,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0101110 : rowFacts (bits7 false true false true true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 2 (p.val:ℤ) [0,1,2,3,3,3,4] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 2 (([0,1,2,3,3,3,4] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0101111 : rowFacts (bits7 false true false true true true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,1,2,3,3,3,3] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,1,2,3,3,3,3] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0110000 : rowFacts (bits7 false true true false false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,1,1,0,0,0,0] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,1,1,0,0,0,0] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0110001 : rowFacts (bits7 false true true false false false true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0110010 : rowFacts (bits7 false true true false false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,1,1,0,0,1,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,1,1,0,0,1,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0110011 : rowFacts (bits7 false true true false false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,1,1,0,0,1,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,1,1,0,0,1,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0110100 : rowFacts (bits7 false true true false true false false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0110101 : rowFacts (bits7 false true true false true false true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row0110110 : rowFacts (bits7 false true true false true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,1,1,0,-1,-1,0] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,1,1,0,-1,-1,0] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0110111 : rowFacts (bits7 false true true false true true true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0111000 : rowFacts (bits7 false true true true false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,1,1,1,2,2,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,1,1,1,2,2,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0111001 : rowFacts (bits7 false true true true false false true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,1,1,1,2,2,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,1,1,1,2,2,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0111010 : rowFacts (bits7 false true true true false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 2 (p.val:ℤ) [0,1,1,1,2,3,4] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 2 (([0,1,1,1,2,3,4] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0111011 : rowFacts (bits7 false true true true false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,1,1,1,2,3,3] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,1,1,1,2,3,3] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0111100 : rowFacts (bits7 false true true true true false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,1,1,1,1,0,0] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,1,1,1,1,0,0] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0111101 : rowFacts (bits7 false true true true true false true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0111110 : rowFacts (bits7 false true true true true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,1,1,1,1,1,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,1,1,1,1,1,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0111111 : rowFacts (bits7 false true true true true true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,1,1,1,1,1,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,1,1,1,1,1,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel

theorem binaryRows01 (c d e f g : Bool) : rowFacts (bits7 false true c d e f g) := by
  cases c <;> cases d <;> cases e <;> cases f <;> cases g
  · exact row0100000
  · exact row0100001
  · exact row0100010
  · exact row0100011
  · exact row0100100
  · exact row0100101
  · exact row0100110
  · exact row0100111
  · exact row0101000
  · exact row0101001
  · exact row0101010
  · exact row0101011
  · exact row0101100
  · exact row0101101
  · exact row0101110
  · exact row0101111
  · exact row0110000
  · exact row0110001
  · exact row0110010
  · exact row0110011
  · exact row0110100
  · exact row0110101
  · exact row0110110
  · exact row0110111
  · exact row0111000
  · exact row0111001
  · exact row0111010
  · exact row0111011
  · exact row0111100
  · exact row0111101
  · exact row0111110
  · exact row0111111

end WangEight.Odd
