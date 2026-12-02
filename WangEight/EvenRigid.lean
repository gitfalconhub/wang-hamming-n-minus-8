import WangEight.EvenCert

namespace WangEight.Even

theorem constant_deficit (b : Fin 3) (j : ℕ) (x : ℤ) :
    supportDeficit b 0 (List.replicate j x) = 0 := by
  unfold supportDeficit
  rw [List.length_replicate]
  by_cases hj : j=6
  · subst j
    simp [supportHits, alternating, List.replicate_succ]
  · cases j with
    | zero => simp
    | succ j =>
      simp [supportHits, hj, List.replicate_succ, List.map_replicate]

/-- Positivity on the six-subsets for arbitrary paired heights. -/
theorem top_signed_nonneg (b : Fin 3) (h : ℤ) (xs : List ℤ) :
    0 ≤ signedDeficit b h xs 6 := by
  apply List.sum_nonneg
  intro d hd
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hd
  exact top_deficit_nonneg b h ys (List.length_of_sublistsLen hy)

theorem top_zero_rigidity7 (b : Fin 3) (h a c d e f g k : ℤ)
    (hz : signedDeficit b h [a,c,d,e,f,g,k] 6 = 0) :
    h=0 ∧ c=a ∧ d=a ∧ e=a ∧ f=a ∧ g=a ∧ k=a := by
  have n0 := top_deficit_nonneg b h [c, d, e, f, g, k] rfl
  have n1 := top_deficit_nonneg b h [a, d, e, f, g, k] rfl
  have n2 := top_deficit_nonneg b h [a, c, e, f, g, k] rfl
  have n3 := top_deficit_nonneg b h [a, c, d, f, g, k] rfl
  have n4 := top_deficit_nonneg b h [a, c, d, e, g, k] rfl
  have n5 := top_deficit_nonneg b h [a, c, d, e, f, k] rfl
  have n6 := top_deficit_nonneg b h [a, c, d, e, f, g] rfl
  simp only [signedDeficit, List.sublistsLen, List.sublistsLenAux, List.map, List.sum_cons, List.sum_nil, Function.comp_apply, id_eq] at hz
  have v0 := (top_deficit_zero_iff b h [c, d, e, f, g, k] rfl).mp (by omega)
  have v1 := (top_deficit_zero_iff b h [a, d, e, f, g, k] rfl).mp (by omega)
  have v2 := (top_deficit_zero_iff b h [a, c, e, f, g, k] rfl).mp (by omega)
  have v3 := (top_deficit_zero_iff b h [a, c, d, f, g, k] rfl).mp (by omega)
  have v4 := (top_deficit_zero_iff b h [a, c, d, e, g, k] rfl).mp (by omega)
  have v5 := (top_deficit_zero_iff b h [a, c, d, e, f, k] rfl).mp (by omega)
  have v6 := (top_deficit_zero_iff b h [a, c, d, e, f, g] rfl).mp (by omega)
  simp only [alternating] at v0 v1 v2 v3 v4 v5 v6
  omega


theorem top_zero_rigidity (b : Fin 3) (h : ℤ) (xs : List ℤ)
    (hlen : xs.length = 7) (hz : signedDeficit b h xs 6 = 0) :
    ∃ x : ℤ, h=0 ∧ xs = List.replicate 7 x := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_length_pos (l:=xs) (by omega)
  obtain ⟨c,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain ⟨d,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain ⟨e,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain ⟨f,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain ⟨g,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain ⟨k,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  have ht : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
  subst t
  obtain ⟨hh,rfl,rfl,rfl,rfl,rfl,rfl⟩ := top_zero_rigidity7 b h a c d e f g k hz
  exact ⟨_,hh,rfl⟩

end WangEight.Even
