import WangEight.OddLocal
import Mathlib.Data.List.Sublists

/-! Seven integer coordinates and their six-cut offsets, with exact inverses. -/
namespace WangEight.Odd

abbrev Shape := Fin 7 → ℤ

def omitOffsets (x : Shape) (h : ℤ) : Shape :=
  ![- x 1 + x 2 - x 3 + x 4 - x 5 + x 6 - h,
    - x 0 + x 2 - x 3 + x 4 - x 5 + x 6 - h,
    - x 0 + x 1 - x 3 + x 4 - x 5 + x 6 - h,
    - x 0 + x 1 - x 2 + x 4 - x 5 + x 6 - h,
    - x 0 + x 1 - x 2 + x 3 - x 5 + x 6 - h,
    - x 0 + x 1 - x 2 + x 3 - x 4 + x 6 - h,
    - x 0 + x 1 - x 2 + x 3 - x 4 + x 5 - h]

def decodeH (w : Shape) : ℤ := - w 0 + w 1 - w 2 + w 3 - w 4 + w 5 - w 6

def decodeX (w : Shape) (z : ℤ) : Shape :=
  ![z,
    z - (w 0 - w 1),
    z - (w 0 - w 1) + (w 1 - w 2),
    z - (w 0 - w 1) + (w 1 - w 2) - (w 2 - w 3),
    z - (w 0 - w 1) + (w 1 - w 2) - (w 2 - w 3) + (w 3 - w 4),
    z - (w 0 - w 1) + (w 1 - w 2) - (w 2 - w 3) + (w 3 - w 4) - (w 4 - w 5),
    z - (w 0 - w 1) + (w 1 - w 2) - (w 2 - w 3) + (w 3 - w 4) - (w 4 - w 5) + (w 5 - w 6)]

theorem decodeH_omit (x : Shape) (h : ℤ) : decodeH (omitOffsets x h) = h := by
  simp [decodeH, omitOffsets]
  ring

theorem decodeX_omit (x : Shape) (h : ℤ) : decodeX (omitOffsets x h) (x 0) = x := by
  funext i
  fin_cases i <;> simp [decodeX, omitOffsets]

theorem omit_decode (w : Shape) (z : ℤ) : omitOffsets (decodeX w z) (decodeH w) = w := by
  funext i
  fin_cases i <;> simp [decodeX, decodeH, omitOffsets] <;> ring

def shapeList (x : Shape) : List ℤ := [x 0, x 1, x 2, x 3, x 4, x 5, x 6]

def signedDeficit (b : Fin 3) (h : ℤ) (xs : List ℤ) (j : ℕ) : ℤ :=
  ((xs.sublistsLen j).map (supportDeficit b h)).sum

def topTotal (b : Fin 3) (w : Shape) : ℕ := ∑ i : Fin 7, costAt b (level (w i))

theorem signedDeficit_six (b : Fin 3) (h : ℤ) (x : Shape) :
    signedDeficit b h (shapeList x) 6 = topTotal b (omitOffsets x h) := by
  simp only [signedDeficit, shapeList, List.sublistsLen, List.sublistsLenAux,
    List.map, List.sum_cons, List.sum_nil, Function.comp_apply, id_eq, supportDeficit_six]
  simp [topTotal, Fin.sum_univ_succ, omitOffsets]

end WangEight.Odd
