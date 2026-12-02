import WangEight.OddZero

/-! Enumerating the binary leading-offset shapes without classical choice. -/
namespace WangEight.Odd

def bits7 (a b c d e f g : Bool) : Shape := fun i => ((![a,b,c,d,e,f,g] i).toNat : ℤ)

theorem bits7_surjective (w : Shape) (hw : ∀ i, w i=0 ∨ w i=1) :
    ∃ a b c d e f g, bits7 a b c d e f g = w := by
  let bit (i : Fin 7) := decide (w i=1)
  have one (i : Fin 7) : ((bit i).toNat : ℤ) = w i := by
    rcases hw i with ha | ha <;> simp [bit,ha]
  refine ⟨bit 0,bit 1,bit 2,bit 3,bit 4,bit 5,bit 6, ?_⟩
  funext i
  fin_cases i
  · exact one 0
  · exact one 1
  · exact one 2
  · exact one 3
  · exact one 4
  · exact one 5
  · exact one 6

theorem exists_shapeList (xs : List ℤ) (hx : xs.length = 7) : ∃ x : Shape, shapeList x = xs := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_pos (l:=xs) (by omega)
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hx; omega)
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hx; omega)
  obtain ⟨d, t, rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hx; omega)
  obtain ⟨e, t, rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hx; omega)
  obtain ⟨f, t, rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hx; omega)
  obtain ⟨g, t, rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hx; omega)
  have ht : t=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hx; omega)
  subst t
  exact ⟨![a,b,c,d,e,f,g],rfl⟩

end WangEight.Odd
