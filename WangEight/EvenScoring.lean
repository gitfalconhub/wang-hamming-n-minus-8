import WangEight.EvenCert

/-! Equality of the certificate's normalized score with the scores of actual
paired cut endpoints (their doubled heights have midpoint 2x+1). -/
namespace WangEight.Even

def phase (s : ℕ) : ℤ := if s % 2 = 0 then -1 else 1

def raw (b : Fin 3) : List ℤ → ℕ → ℕ → ℤ → ℕ
  | [], s, used, z => if s%2=0 ∧ used≤6 then freeSigns b s z else 0
  | x :: xs, s, used, z =>
    raw b xs (s+1) (used+1) (z + phase s * (2*x+1)) +
    raw b xs s (used+2) (z-2*phase s*orient x)

private theorem orient_bound (x : ℤ) : orient x=1 ∨ orient x= -1 := by
  unfold orient; split <;> simp_all

theorem orient_relative (base x : ℤ) :
    orient (orient base * (x-base)) = orient base * orient x := by
  by_cases h0 : base % 2 = 0
  · simp only [orient, if_pos h0, one_mul]
    split <;> split <;> omega
  · simp only [orient, if_neg h0, neg_one_mul]
    split <;> split <;> omega

theorem base_change (b : Fin 3) (base : ℤ) (xs : List ℤ) (s used : ℕ) (z : ℤ) :
    countPatterns b (xs.map (fun x => orient base*(x-base))) s used (phase s)
      (orient base*(z + if s%2=0 then 0 else 2*base+1)) = raw b xs s used z := by
  induction xs generalizing s used z with
  | nil =>
    simp only [List.map_nil, raw, countPatterns]
    split
    · rename_i h
      rw [if_pos h.1, add_zero]
      rcases orient_bound base with h | h
      · rw [h, one_mul]
      · rw [h, neg_one_mul, freeSigns_symmetric]
    · rfl
  | cons x xs ih =>
    simp only [List.map_cons, countPatterns, raw]
    have next : phase (s+1) = - phase s := by
      unfold phase
      split <;> split <;> omega
    congr 1
    · rw [← next, ← ih (s+1) (used+1) (z+phase s*(2*x+1))]
      congr 1
      by_cases hs : s%2=0
      · have ht : (s+1)%2≠0 := by omega
        simp [phase,hs,ht]; ring
      · have ht : (s+1)%2=0 := by omega
        simp [phase,hs,ht]; ring
    · rw [← ih s (used+2) (z-2*phase s*orient x)]
      congr 1
      rw [orient_relative]; ring

theorem supportHits_eq_raw (b : Fin 3) (h : ℤ) (xs : List ℤ) :
    supportHits b h xs = raw b xs 0 0 (-2*h) := by
  by_cases hs : xs.length=6
  · obtain ⟨a,t,rfl⟩ := List.exists_cons_of_length_pos (l:=xs) (by omega)
    obtain ⟨c,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hs; omega)
    obtain ⟨d,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hs; omega)
    obtain ⟨e,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hs; omega)
    obtain ⟨f,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hs; omega)
    obtain ⟨g,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hs; omega)
    have ht : t=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hs; omega)
    subst t
    rw [supportHits, if_pos hs]
    norm_num [raw, phase, alternating]
    congr 1
    ring
  · rw [supportHits, if_neg hs]
    convert base_change b (xs.headD 0) xs 0 0 (-2*h) using 2 <;> simp [phase]
    ring

end WangEight.Even
