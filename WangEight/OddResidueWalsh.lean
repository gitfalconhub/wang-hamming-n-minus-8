import WangEight.OddFineTable
import WangEight.OddGain

/-! Within a fixed low-bit pattern, one parity bit determines each finer group residue. -/
namespace WangEight.Odd

def addHigh (low high : Shape) : Shape := fun i => low i + 2*high i

theorem decodeH_high (low high : Shape) :
    decodeH (addHigh low high)%4 = (decodeH low+2*(shapeList high).sum)%4 := by
  simp [decodeH,addHigh,shapeList]; omega

theorem decodeX_high (low high : Shape) (z : ℤ) (i : Fin 7) :
    decodeX (addHigh low high) z i%4 = (decodeX low z i+2*(high 0+high i))%4 := by
  fin_cases i <;> simp [decodeX,addHigh] <;> omega

private theorem alt_high (s : List (Fin 7)) (x y high : Shape) (u : ℤ)
    (hw : ∀i, x i%4=(y i+2*(u+high i))%4) :
    WangEight.Even.alternating (s.map x)%4 = (WangEight.Even.alternating (s.map y) +
      2*((s.map high).sum+if s.length%2=0 then 0 else u))%4 := by
  induction s with
  | nil => simp [WangEight.Even.alternating]
  | cons i s ih =>
    simp only [List.map_cons,WangEight.Even.alternating,List.sum_cons,List.length_cons]
    have e := hw i
    by_cases even : s.length%2=0
    · rw [if_pos even] at ih; rw [if_neg (by omega : ¬(s.length+1)%2=0)]; omega
    · rw [if_neg even] at ih; rw [if_pos (by omega : (s.length+1)%2=0)]; omega

/-- For even singleton groups the relevant bit is the parity of the sum of
upper bits outside those positions. The version using a difference of sums
also applies to arbitrary lists of positions. -/
theorem group_high_even (g : Group) (low high : Shape) (z : ℤ) (he : g.singles.length%2=0) :
    arg (decodeH (addHigh low high)) (decodeX (addHigh low high) z) g%4 =
      (arg (decodeH low) (decodeX low z) g + 2*((shapeList high).sum-(g.singles.map high).sum))%4 := by
  have a := alt_high g.singles (decodeX (addHigh low high) z) (decodeX low z) high (high 0)
    (decodeX_high low high z)
  have h := decodeH_high low high
  simp only [arg,halfOffset,if_pos he] at *
  omega

/-- An odd singleton group has the same parity after every high-bit assignment. -/
theorem group_high_odd (g : Group) (low high : Shape) (z : ℤ) (he : ¬g.singles.length%2=0) :
    arg (decodeH (addHigh low high)) (decodeX (addHigh low high) z) g%2 =
      arg (decodeH low) (decodeX low z) g%2 := by
  have a := alt_high g.singles (decodeX (addHigh low high) z) (decodeX low z) high (high 0)
    (decodeX_high low high z)
  have h := decodeH_high low high
  simp only [arg,halfOffset,if_neg he] at *
  omega

/-- For binary high coordinates, this is the parity of the ones outside the singleton list. -/
def highBit (g : Group) (high : Shape) : Bool :=
  decide (((shapeList high).sum-(g.singles.map high).sum)%2=1)

/-- The two possible contributions for a fixed low orientation. -/
def groupCell (b : Fin 3) (j : ℕ) (low : Shape) (z : ℤ) (g : Group) (bit : Bool) : ℕ :=
  let raw := arg (decodeH low) (decodeX low z) g
  fineQuick b j g.singles.length (posCount g (decodeX low z))
    ((raw + if g.singles.length%2=0 ∧ bit=true then 2 else 0)%period g.singles.length)

theorem posCount_high (g : Group) (low high : Shape) (z : ℤ) :
    posCount g (decodeX (addHigh low high) z) = posCount g (decodeX low z) := by
  have eq : (fun i => direction (decodeX (addHigh low high) z i)) =
      (fun i => direction (decodeX low z i)) := by
    funext i
    have h := decodeX_high low high z i
    unfold direction; split <;> split <;> omega
  simp only [posCount,eq]

theorem fineQuick_high (b : Fin 3) (j : ℕ) (low high : Shape) (z : ℤ) (g : Group) :
    fineQuick b j g.singles.length (posCount g (decodeX (addHigh low high) z))
      ((arg (decodeH (addHigh low high)) (decodeX (addHigh low high) z) g)%period g.singles.length) =
      groupCell b j low z g (highBit g high) := by
  rw [posCount_high]
  unfold groupCell
  congr 1
  by_cases he : g.singles.length%2=0
  · have a := group_high_even g low high z he
    unfold period
    simp only [he,if_true,true_and,highBit,decide_eq_true_eq]
    split <;> omega
  · have a := group_high_odd g low high z he
    simpa [period,he] using a

theorem fineSum_high (b : Fin 3) (j : ℕ) (low high : Shape) (z : ℤ) :
    fineSum b (decodeH (addHigh low high)) (decodeX (addHigh low high) z) j =
    (groups.map (fun g => groupCell b j low z g (highBit g high))).sum := by
  unfold fineSum
  congr 1
  apply List.map_congr_left
  intro g _
  exact fineQuick_high b j low high z g

end WangEight.Odd
