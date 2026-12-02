import WangEight.EvenFive

namespace WangEight.Even

def fifthFloor (b : Fin 3) : ℤ := if b.val=0 then -8 else 0

def checkOrientations (b : Fin 3) (w : Shape) : Bool :=
  let h := decodeH w
  decide (fifthFloor b ≤ fastD5 b h (shapeList (decodeX w 0))) &&
    decide (fifthFloor b ≤ fastD5 b h (shapeList (decodeX w 1)))

def checkRow (b : Fin 3) : List ℤ → Bool
  | [a,c,d,e,f,g,k] => checkOrientations b ![a,c,d,e,f,g,k]
  | _ => false

theorem checkRow_shape (b : Fin 3) (w : Shape) :
    checkRow b (shapeList w) = checkOrientations b w := by
  have e : ![w 0,w 1,w 2,w 3,w 4,w 5,w 6] = w := by funext i; fin_cases i <;> rfl
  change checkOrientations b ![w 0,w 1,w 2,w 3,w 4,w 5,w 6] = _
  rw [e]

theorem sparse_fifth_of_check (b : Fin 3) (cert :
    (sparseRows b 7 (shortBudget b)).all (checkRow b) = true)
    (h : ℤ) (x : Shape) (hl : signedDeficit b h (shapeList x) 6 ≤ shortBudget b) :
    fifthFloor b ≤ signedDeficit b h (shapeList x) 5 := by
  have ok := List.all_eq_true.mp cert _ (short_row_mem b h x hl)
  rw [checkRow_shape] at ok
  simp only [checkOrientations,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨he,ho⟩ := ok
  rw [deficit_decoded,←fastD5_eq]
  by_cases hx : x 0%2=0
  · rw [hx]; exact he
  · rw [show x 0%2=1 by omega]; exact ho

end WangEight.Even
