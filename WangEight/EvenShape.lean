import WangEight.EvenTotals
import WangEight.OddShape

/-! Inversion, common-translation symmetry and height budgets of the seven
even cut groups. The inverse itself is shared with the odd calculation. -/
namespace WangEight.Even

abbrev Shape := WangEight.Odd.Shape
abbrev offsets := WangEight.Odd.omitOffsets
abbrev decodeH := WangEight.Odd.decodeH
abbrev decodeX := WangEight.Odd.decodeX
abbrev shapeList := WangEight.Odd.shapeList

def singleCost (b : Fin 3) (w : ℤ) : ℤ :=
  (freeSigns b 6 0 : ℤ) - freeSigns b 6 (2*w)

theorem six_explicit (b : Fin 3) (h a c d e f g : ℤ) :
    supportDeficit b h [a,c,d,e,f,g] = singleCost b (-a+c-d+e-f+g-h) := by
  simp [supportDeficit,supportHits,alternating,singleCost]
  congr 3; ring

theorem top_shape (b : Fin 3) (h : ℤ) (x : Shape) :
    signedDeficit b h (shapeList x) 6 = ∑ i : Fin 7, singleCost b (offsets x h i) := by
  simp only [signedDeficit, shapeList, WangEight.Odd.shapeList, List.sublistsLen,
    List.sublistsLenAux,List.map,List.sum_cons,List.sum_nil,Function.comp_apply,id_eq,six_explicit]
  simp [Fin.sum_univ_succ,offsets,WangEight.Odd.omitOffsets]

theorem alternating_shift6 (xs : List ℤ) (z : ℤ) (hl : xs.length=6) :
    alternating (xs.map (fun a => a+z))=alternating xs := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_length_pos (l:=xs) (by omega)
  obtain ⟨c,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨d,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨e,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨f,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨g,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  have ht : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
  subst t
  simp [alternating]; ring

theorem support_even_shift (b : Fin 3) (h z : ℤ) (xs : List ℤ) :
    supportHits b h (xs.map (fun a => a+2*z)) = supportHits b h xs := by
  by_cases h6 : xs.length=6
  · simp only [supportHits,List.length_map,if_pos h6, alternating_shift6 _ _ h6]
  · cases xs with
    | nil => rfl
    | cons a xs =>
      have o : orient (a+2*z) = orient a := by
        simp [orient, Int.add_emod]
      simp only [List.length_cons] at h6
      simp only [supportHits,List.length_map,List.length_cons,if_neg h6,List.map_cons,List.headD_cons,o,List.map_map,
        Function.comp_def,add_sub_add_right_eq_sub,sub_self,mul_zero]

theorem deficit_even_shift (b : Fin 3) (h z : ℤ) (xs : List ℤ) (j : ℕ) :
    signedDeficit b h (xs.map (fun a => a+2*z)) j = signedDeficit b h xs j := by
  simp [signedDeficit,sublistsLen_map_eq,List.map_map,Function.comp_def,supportDeficit,support_even_shift]
  rfl

theorem decode_mod2 (w : Shape) (z : ℤ) : shapeList (decodeX w z) =
    (shapeList (decodeX w (z%2))).map (fun a => a + 2*(z/2)) := by
  simp [shapeList,decodeX,WangEight.Odd.shapeList,WangEight.Odd.decodeX]
  omega

theorem deficit_decoded (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) :
    signedDeficit b h (shapeList x) j =
    signedDeficit b (decodeH (offsets x h)) (shapeList (decodeX (offsets x h) (x 0%2))) j := by
  have he := decode_mod2 (offsets x h) (x 0)
  have eX : decodeX (offsets x h) (x 0) = x := WangEight.Odd.decodeX_omit x h
  have eH : decodeH (offsets x h) = h := WangEight.Odd.decodeH_omit x h
  rw [eX] at he
  rw [eH, he, deficit_even_shift]

theorem cost_nonneg (b : Fin 3) (w : ℤ) : 0≤singleCost b w := by
  by_cases hw : w=0
  · simp [hw,singleCost]
  · have := top_bound_strict b w hw
    unfold singleCost; omega

end WangEight.Even
