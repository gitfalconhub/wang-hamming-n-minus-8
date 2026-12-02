import WangEight.OddRowCore

/-! Closed exact binary-offset cases. Each finite decision is reduced by the Lean kernel. -/
namespace WangEight.Odd

set_option maxRecDepth 200000
set_option maxHeartbeats 1000000000

private theorem row0000000 : rowFacts (bits7 false false false false false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,0,0,0,0,0] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,0,0,0,0,0] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0000001 : rowFacts (bits7 false false false false false false true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0000010 : rowFacts (bits7 false false false false false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,0,0,0,0,1,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,0,0,0,0,1,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0000011 : rowFacts (bits7 false false false false false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,0,0,0,1,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,0,0,0,1,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0000100 : rowFacts (bits7 false false false false true false false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0000101 : rowFacts (bits7 false false false false true false true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row0000110 : rowFacts (bits7 false false false false true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,0,0,-1,-1,0] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,0,0,-1,-1,0] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0000111 : rowFacts (bits7 false false false false true true true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0001000 : rowFacts (bits7 false false false true false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,0,0,1,2,2,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,0,0,1,2,2,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0001001 : rowFacts (bits7 false false false true false false true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,0,1,2,2,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,0,1,2,2,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0001010 : rowFacts (bits7 false false false true false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 2 (p.val:ℤ) [0,0,0,1,2,3,4] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 2 (([0,0,0,1,2,3,4] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0001011 : rowFacts (bits7 false false false true false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,0,0,1,2,3,3] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,0,0,1,2,3,3] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0001100 : rowFacts (bits7 false false false true true false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,0,1,1,0,0] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,0,1,1,0,0] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0001101 : rowFacts (bits7 false false false true true false true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0001110 : rowFacts (bits7 false false false true true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,0,0,1,1,1,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,0,0,1,1,1,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0001111 : rowFacts (bits7 false false false true true true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,0,1,1,1,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,0,1,1,1,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0010000 : rowFacts (bits7 false false true false false false false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0010001 : rowFacts (bits7 false false true false false false true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row0010010 : rowFacts (bits7 false false true false false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,-1,-2,-2,-1,0] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,-1,-2,-2,-1,0] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0010011 : rowFacts (bits7 false false true false false true true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0010100 : rowFacts (bits7 false false true false true false false) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row0010101 : rowFacts (bits7 false false true false true false true) := by
  intro hn
  change 0 ≤ (-3 : ℤ) at hn
  omega
private theorem row0010110 : rowFacts (bits7 false false true false true true false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0010111 : rowFacts (bits7 false false true false true true true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row0011000 : rowFacts (bits7 false false true true false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,-1,-1,0,0,0] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,-1,-1,0,0,0] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0011001 : rowFacts (bits7 false false true true false false true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0011010 : rowFacts (bits7 false false true true false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,0,-1,-1,0,1,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,0,-1,-1,0,1,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0011011 : rowFacts (bits7 false false true true false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,-1,-1,0,1,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,-1,-1,0,1,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0011100 : rowFacts (bits7 false false true true true false false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row0011101 : rowFacts (bits7 false false true true true false true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row0011110 : rowFacts (bits7 false false true true true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,-1,-1,-1,-1,0] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,-1,-1,-1,-1,0] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row0011111 : rowFacts (bits7 false false true true true true true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega

theorem binaryRows00 (c d e f g : Bool) : rowFacts (bits7 false false c d e f g) := by
  cases c <;> cases d <;> cases e <;> cases f <;> cases g
  · exact row0000000
  · exact row0000001
  · exact row0000010
  · exact row0000011
  · exact row0000100
  · exact row0000101
  · exact row0000110
  · exact row0000111
  · exact row0001000
  · exact row0001001
  · exact row0001010
  · exact row0001011
  · exact row0001100
  · exact row0001101
  · exact row0001110
  · exact row0001111
  · exact row0010000
  · exact row0010001
  · exact row0010010
  · exact row0010011
  · exact row0010100
  · exact row0010101
  · exact row0010110
  · exact row0010111
  · exact row0011000
  · exact row0011001
  · exact row0011010
  · exact row0011011
  · exact row0011100
  · exact row0011101
  · exact row0011110
  · exact row0011111

end WangEight.Odd
