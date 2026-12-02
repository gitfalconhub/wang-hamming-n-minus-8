import WangEight.OddFiveMargin

/-! Parametrization of the small positive six-cut deficits, at width five. -/
namespace WangEight.Odd.Five
open WangEight.Odd

/-- Each low-cost omitted offset is encoded by one digit. -/
def digits (a b c d e f g : Fin 6) : Shape :=
  fun i => ((![a,b,c,d,e,f,g] i).val : ℤ) - 2

theorem digit_bounds (w : ℤ) (h : costAt 2 (level w) < 39) : -2≤w ∧ w≤3 := by
  have h' : level w < 3 := by
    let l := level w
    change costAt 2 l < 39 at h
    change l < 3
    by_cases hi : 6≤l
    · rw [costAt_ge_six _ _ hi] at h; contradiction
    · interval_cases l <;> first | decide | contradiction
  unfold level at h'
  split at h' <;> omega

theorem digits_surj (w : Shape) (ht : topTotal 2 w < 39) :
    ∃ a b c d e f g, digits a b c d e f g = w := by
  have hb (i : Fin 7) : -2 ≤ w i ∧ w i ≤ 3 := by
    apply digit_bounds
    refine lt_of_le_of_lt ?_ ht
    exact Finset.single_le_sum (f := fun i : Fin 7 => costAt 2 (level (w i))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let digit (i : Fin 7) : Fin 6 := ⟨(w i+2).toNat, by have := hb i; omega⟩
  have get (i : Fin 7) : (↑(digit i).val : ℤ)-2 = w i := by
    have := hb i
    dsimp [digit]; omega
  refine ⟨digit 0,digit 1,digit 2,digit 3,digit 4,digit 5,digit 6,?_⟩
  funext i
  fin_cases i <;> apply get

/-- Ordinary finite input form, suitable for independent batch certificates. -/
def works (w : Shape) (p : Fin 2) : Prop :=
  0≤decodeH w → 0<topTotal 2 w → topTotal 2 w<39 →
  rowCondition (decodeH w) (shapeList (decodeX w (p.val:ℤ))) (topTotal 2 w)

instance (w : Shape) (p : Fin 2) : Decidable (works w p) := by unfold works; infer_instance

theorem positive_of_rows (x : Shape) (h : ℤ) (hh : 0≤h) (m : ℕ) (hm : 11≤m)
    (ht : 0<topTotal 2 (omitOffsets x h))
    (rows : ∀ a c d e f g k : Fin 6, ∀ p : Fin 2, works (digits a c d e f g k) p) :
    0 ≤ localMargin 2 h (shapeList x) m := by
  by_cases hi : 39 ≤ topTotal 2 (omitOffsets x h)
  · exact nonnegHigh 2 m h x hm hi
  obtain ⟨a,c,d,e,f,g,k,hw⟩ := digits_surj _ (by omega : topTotal 2 (omitOffsets x h) < 39)
  let p : Fin 2 := ⟨(x 0 % 2).toNat, by omega⟩
  have hp : (p.val:ℤ) = x 0%2 := by dsimp [p]; omega
  have row := rows a c d e f g k p
  unfold works at row
  rw [hw, decodeH_omit,hp] at row
  exact margin_of_condition x h (x 0/2) _ m hm (Mixed.split_origin x h) (row hh ht (by omega))

end WangEight.Odd.Five
