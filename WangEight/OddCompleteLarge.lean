import WangEight.OddRows00
import WangEight.OddRows01
import WangEight.OddRows10
import WangEight.OddRows11

/-! Unconditional local inequalities on seven arbitrary selected pairs at large odd lengths. -/
namespace WangEight.Odd

theorem binary_row_facts (w : Shape) (hw : ∀ i, w i=0 ∨ w i=1) : rowFacts w := by
  obtain ⟨a,b,c,d,e,f,g,rfl⟩ := bits7_surjective w hw
  cases a <;> cases b
  · exact binaryRows00 _ _ _ _ _
  · exact binaryRows01 _ _ _ _ _
  · exact binaryRows10 _ _ _ _ _
  · exact binaryRows11 _ _ _ _ _

theorem nonnegZero (b : Fin 3) (h : ℤ) (x : Shape) (m : ℕ) (hm : 7 ≤ m)
    (hh : 0 ≤ h) (hz : topTotal b (omitOffsets x h) = 0) :
    0 ≤ localMargin b h (shapeList x) m := by
  let w := omitOffsets x h
  have hd : decodeH w = h := decodeH_omit x h
  have bits := (topTotal_zero_iff b w).mp hz
  obtain ⟨win, checks⟩ := binary_row_facts w bits (by omega)
  have hs := safe_with_window b (decodeH w) (shapeList (decodeX w 0)) (x 0) win (checks b)
  have he : shapeList x = (shapeList (decodeX w 0)).map (·+x 0) :=
    calc
      _ = shapeList (decodeX w (x 0)) := congrArg shapeList (decodeX_omit x h).symm
      _ = _ := decodeX_shift w (x 0)
  rw [hd, ← he] at hs
  apply all_lengths_of_safe b h (shapeList x) m hm _ hs
  rw [signedDeficit_six, hz]
  rfl

theorem local_nonneg_large (b : Fin 3) (h : ℤ) (xs : List ℤ) (m : ℕ) (hh : 0 ≤ h)
    (hlen : xs.length=7) (hm : startAny b ≤ m) : 0 ≤ localMargin b h xs m := by
  obtain ⟨x,rfl⟩ := exists_shapeList xs hlen
  by_cases hz : topTotal b (omitOffsets x h)=0
  · have hb : 7 ≤ startAny b := by fin_cases b <;> decide
    exact nonnegZero b h x m (hb.trans hm) hh hz
  · exact nonnegAny b m h x hm hz

end WangEight.Odd
