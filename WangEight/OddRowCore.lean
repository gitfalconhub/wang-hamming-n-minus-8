import WangEight.OddBinary
import WangEight.OddWindow
import WangEight.OddSuffix

/-! The exact finite assertions for a binary omitted-offset profile. -/
namespace WangEight.Odd

def rowFacts (w : Shape) : Prop :=
  0 ≤ decodeH w →
    (∀ p : Fin 2, windowCheck (decodeH w) (p.val:ℤ) (shapeList (decodeX w 0)) = true) ∧
    ∀ (b : Fin 3) (t : Fin 22), shapeCheck b (decodeH w)
      ((shapeList (decodeX w 0)).map (·+((t.val:ℤ)-10))) = true

instance decRowFacts (w : Shape) : Decidable (rowFacts w) := by
  unfold rowFacts
  infer_instance

theorem safe_with_window (b : Fin 3) (h : ℤ) (xs : List ℤ) (z : ℤ)
    (hw : ∀ p : Fin 2, windowCheck h (p.val:ℤ) xs = true)
    (hc : ∀ t : Fin 22, shapeCheck b h (xs.map (·+((t.val:ℤ)-10)))=true) :
    shapeCheck b h (xs.map (·+z))=true := by
  by_cases hr : -10 ≤ z ∧ z ≤ 11
  · let t : Fin 22 := ⟨(z+10).toNat, by omega⟩
    have he : (t.val:ℤ)-10 = z := by dsimp [t]; omega
    simpa only [he] using hc t
  let p : Fin 2 := ⟨(z % 2).toNat, by omega⟩
  let t : Fin 22 := ⟨20+p.val, by have := p.isLt; omega⟩
  let z' : ℤ := (t.val:ℤ)-10
  have he : z' = 10 + p.val := by dsimp [z',t]; omega
  have hp : (p.val:ℤ)=z%2 := by dsimp [p]; omega
  have eqs (j : ℕ) (hj : j ≤ 6) : fastD b h (xs.map (·+z)) j =
      fastD b h (xs.map (·+z')) j := by
    rw [← signed_eq_fast _ _ _ _ hj, ← signed_eq_fast _ _ _ _ hj]
    exact signedDeficit_window b h (p.val:ℤ) z z' xs j (hw p) (by omega) (by omega)
      (by omega) (by omega)
  have hsafe := hc t
  change shapeCheck b h (xs.map (·+z')) = true at hsafe
  simpa only [shapeCheck, eqs 1 (by decide), eqs 2 (by decide), eqs 3 (by decide),
    eqs 4 (by decide), eqs 5 (by decide)] using hsafe

end WangEight.Odd
