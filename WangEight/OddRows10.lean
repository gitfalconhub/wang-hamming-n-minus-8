import WangEight.OddRowCore

/-! Closed exact binary-offset cases. Each finite decision is reduced by the Lean kernel. -/
namespace WangEight.Odd

set_option maxRecDepth 200000
set_option maxHeartbeats 1000000000

private theorem row1000000 : rowFacts (bits7 true false false false false false false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1000001 : rowFacts (bits7 true false false false false false true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1000010 : rowFacts (bits7 true false false false false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,-1,-1,-1,-1,0,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,-1,-1,-1,-1,0,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1000011 : rowFacts (bits7 true false false false false true true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1000100 : rowFacts (bits7 true false false false true false false) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1000101 : rowFacts (bits7 true false false false true false true) := by
  intro hn
  change 0 ≤ (-3 : ℤ) at hn
  omega
private theorem row1000110 : rowFacts (bits7 true false false false true true false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1000111 : rowFacts (bits7 true false false false true true true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1001000 : rowFacts (bits7 true false false true false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,-1,-1,0,1,1,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,-1,-1,0,1,1,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1001001 : rowFacts (bits7 true false false true false false true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1001010 : rowFacts (bits7 true false false true false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,-1,-1,0,1,2,3] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,-1,-1,0,1,2,3] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1001011 : rowFacts (bits7 true false false true false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,-1,-1,0,1,2,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,-1,-1,0,1,2,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1001100 : rowFacts (bits7 true false false true true false false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1001101 : rowFacts (bits7 true false false true true false true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1001110 : rowFacts (bits7 true false false true true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,-1,-1,0,0,0,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,-1,-1,0,0,0,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1001111 : rowFacts (bits7 true false false true true true true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1010000 : rowFacts (bits7 true false true false false false false) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1010001 : rowFacts (bits7 true false true false false false true) := by
  intro hn
  change 0 ≤ (-3 : ℤ) at hn
  omega
private theorem row1010010 : rowFacts (bits7 true false true false false true false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1010011 : rowFacts (bits7 true false true false false true true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1010100 : rowFacts (bits7 true false true false true false false) := by
  intro hn
  change 0 ≤ (-3 : ℤ) at hn
  omega
private theorem row1010101 : rowFacts (bits7 true false true false true false true) := by
  intro hn
  change 0 ≤ (-4 : ℤ) at hn
  omega
private theorem row1010110 : rowFacts (bits7 true false true false true true false) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1010111 : rowFacts (bits7 true false true false true true true) := by
  intro hn
  change 0 ≤ (-3 : ℤ) at hn
  omega
private theorem row1011000 : rowFacts (bits7 true false true true false false false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1011001 : rowFacts (bits7 true false true true false false true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1011010 : rowFacts (bits7 true false true true false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,-1,-2,-2,-1,0,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,-1,-2,-2,-1,0,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1011011 : rowFacts (bits7 true false true true false true true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1011100 : rowFacts (bits7 true false true true true false false) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1011101 : rowFacts (bits7 true false true true true false true) := by
  intro hn
  change 0 ≤ (-3 : ℤ) at hn
  omega
private theorem row1011110 : rowFacts (bits7 true false true true true true false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1011111 : rowFacts (bits7 true false true true true true true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega

theorem binaryRows10 (c d e f g : Bool) : rowFacts (bits7 true false c d e f g) := by
  cases c <;> cases d <;> cases e <;> cases f <;> cases g
  · exact row1000000
  · exact row1000001
  · exact row1000010
  · exact row1000011
  · exact row1000100
  · exact row1000101
  · exact row1000110
  · exact row1000111
  · exact row1001000
  · exact row1001001
  · exact row1001010
  · exact row1001011
  · exact row1001100
  · exact row1001101
  · exact row1001110
  · exact row1001111
  · exact row1010000
  · exact row1010001
  · exact row1010010
  · exact row1010011
  · exact row1010100
  · exact row1010101
  · exact row1010110
  · exact row1010111
  · exact row1011000
  · exact row1011001
  · exact row1011010
  · exact row1011011
  · exact row1011100
  · exact row1011101
  · exact row1011110
  · exact row1011111

end WangEight.Odd
