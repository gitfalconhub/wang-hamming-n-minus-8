import WangEight.OddRowCore

/-! Closed exact binary-offset cases. Each finite decision is reduced by the Lean kernel. -/
namespace WangEight.Odd

set_option maxRecDepth 200000
set_option maxHeartbeats 1000000000

private theorem row1100000 : rowFacts (bits7 true true false false false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,1,1,1,1,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,1,1,1,1,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1100001 : rowFacts (bits7 true true false false false false true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1100010 : rowFacts (bits7 true true false false false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,0,1,1,1,2,3] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,0,1,1,1,2,3] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1100011 : rowFacts (bits7 true true false false false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,1,1,1,2,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,1,1,1,2,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1100100 : rowFacts (bits7 true true false false true false false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1100101 : rowFacts (bits7 true true false false true false true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1100110 : rowFacts (bits7 true true false false true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,1,1,0,0,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,1,1,0,0,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1100111 : rowFacts (bits7 true true false false true true true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1101000 : rowFacts (bits7 true true false true false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,0,1,2,3,3,3] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,0,1,2,3,3,3] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1101001 : rowFacts (bits7 true true false true false false true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,1,2,3,3,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,1,2,3,3,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1101010 : rowFacts (bits7 true true false true false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 2 (p.val:ℤ) [0,0,1,2,3,4,5] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 2 (([0,0,1,2,3,4,5] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1101011 : rowFacts (bits7 true true false true false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,0,1,2,3,4,4] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,0,1,2,3,4,4] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1101100 : rowFacts (bits7 true true false true true false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,1,2,2,1,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,1,2,2,1,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1101101 : rowFacts (bits7 true true false true true false true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1101110 : rowFacts (bits7 true true false true true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,0,1,2,2,2,3] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,0,1,2,2,2,3] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1101111 : rowFacts (bits7 true true false true true true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,1,2,2,2,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,1,2,2,2,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1110000 : rowFacts (bits7 true true true false false false false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1110001 : rowFacts (bits7 true true true false false false true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1110010 : rowFacts (bits7 true true true false false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,0,-1,-1,0,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,0,-1,-1,0,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1110011 : rowFacts (bits7 true true true false false true true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1110100 : rowFacts (bits7 true true true false true false false) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1110101 : rowFacts (bits7 true true true false true false true) := by
  intro hn
  change 0 ≤ (-3 : ℤ) at hn
  omega
private theorem row1110110 : rowFacts (bits7 true true true false true true false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1110111 : rowFacts (bits7 true true true false true true true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1111000 : rowFacts (bits7 true true true true false false false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,0,0,1,1,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,0,0,1,1,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1111001 : rowFacts (bits7 true true true true false false true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1111010 : rowFacts (bits7 true true true true false true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 1 (p.val:ℤ) [0,0,0,0,1,2,3] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 1 (([0,0,0,0,1,2,3] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1111011 : rowFacts (bits7 true true true true false true true) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,0,0,1,2,2] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,0,0,1,2,2] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1111100 : rowFacts (bits7 true true true true true false false) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega
private theorem row1111101 : rowFacts (bits7 true true true true true false true) := by
  intro hn
  change 0 ≤ (-2 : ℤ) at hn
  omega
private theorem row1111110 : rowFacts (bits7 true true true true true true false) := by
  intro _
  change (∀ p : Fin 2, windowCheck 0 (p.val:ℤ) [0,0,0,0,0,0,1] = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b 0 (([0,0,0,0,0,0,1] : List ℤ).map (·+((t.val:ℤ)-10))) = true
  decide +kernel
private theorem row1111111 : rowFacts (bits7 true true true true true true true) := by
  intro hn
  change 0 ≤ (-1 : ℤ) at hn
  omega

theorem binaryRows11 (c d e f g : Bool) : rowFacts (bits7 true true c d e f g) := by
  cases c <;> cases d <;> cases e <;> cases f <;> cases g
  · exact row1100000
  · exact row1100001
  · exact row1100010
  · exact row1100011
  · exact row1100100
  · exact row1100101
  · exact row1100110
  · exact row1100111
  · exact row1101000
  · exact row1101001
  · exact row1101010
  · exact row1101011
  · exact row1101100
  · exact row1101101
  · exact row1101110
  · exact row1101111
  · exact row1110000
  · exact row1110001
  · exact row1110010
  · exact row1110011
  · exact row1110100
  · exact row1110101
  · exact row1110110
  · exact row1110111
  · exact row1111000
  · exact row1111001
  · exact row1111010
  · exact row1111011
  · exact row1111100
  · exact row1111101
  · exact row1111110
  · exact row1111111

end WangEight.Odd
