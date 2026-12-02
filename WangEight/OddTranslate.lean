import WangEight.OddLocal

/-! Exact treatment of a common shift of all selected paired heights. -/
namespace WangEight.Odd

private def phaseAt (s : ℕ) : ℤ := if s%2=0 then -1 else 1
private def offsetAt (s : ℕ) (z : ℤ) : ℤ := if s%2=0 then 0 else -2*z

/-- Scores with a common translate separated from all singleton offsets. -/
def movingHits (width : ℕ) (h z : ℤ) : List ℤ → ℕ → ℕ → ℤ → ℕ
  | [], s, used, v =>
    if used + s%2 ≤ 6 then
      hit width s (v + if s%2=1 then 4*h-2*z else 0)
    else 0
  | x::xs, s, used, v =>
    movingHits width h z xs (s+1) (used+1) (v+phaseAt s*(2*x+1)) +
      movingHits width h z xs s (used+2) (v-2*phaseAt s*direction (x+z))

private theorem phaseAt_succ (s : ℕ) : phaseAt (s+1) = -phaseAt s := by
  unfold phaseAt
  split <;> split <;> omega

private theorem offsetAt_succ (s : ℕ) (z : ℤ) :
    offsetAt (s+1) z = offsetAt s z + phaseAt s * (2*z) := by
  unfold phaseAt offsetAt
  split <;> split <;> simp_all <;> omega

theorem patternHits_translate (width : ℕ) (h z : ℤ) (xs : List ℤ)
    (s used : ℕ) (v : ℤ) :
    patternHits width h (xs.map (·+z)) s used (phaseAt s) (v+offsetAt s z) =
      movingHits width h z xs s used v := by
  induction xs generalizing s used v with
  | nil =>
    rcases Nat.mod_two_eq_zero_or_one s with he | ho
    · simp [patternHits, movingHits, offsetAt, he]
    · simp [patternHits, movingHits, offsetAt, ho]
      ring_nf
  | cons x xs ih =>
    simp only [List.map_cons, patternHits, movingHits]
    rw [← ih (s+1) (used+1), ← ih s (used+2), phaseAt_succ, offsetAt_succ]
    congr 2 <;> ring

theorem supportHits_translate (b : Fin 3) (h z : ℤ) (xs : List ℤ) :
    supportHits b h (xs.map (·+z)) = movingHits (2*(b:ℕ)+1) h z xs 0 0 (-(2*h+1)) := by
  simpa [supportHits, phaseAt, offsetAt] using patternHits_translate (2*(b:ℕ)+1) h z xs 0 0 (-(2*h+1))

private theorem hit_far_shift (width s : ℕ) (v h z : ℤ) (hw : width ≤ 5) (hs : s ≤ 6)
    (hv : -100 ≤ v ∧ v ≤ 100) (hh : -4 ≤ h ∧ h ≤ 4) (hz : z ≤ -64 ∨ 64 ≤ z) :
    hit width s (v + (4*h-2*z)) = 0 := hit_zero_of_far (by omega)

theorem movingHits_far_agree (width : ℕ) (h z z' : ℤ) (xs : List ℤ)
    (s used : ℕ) (v : ℤ) (hw : width ≤ 5) (hh : -4 ≤ h ∧ h ≤ 4)
    (hz : z ≤ -64 ∨ 64 ≤ z) (hz' : z' ≤ -64 ∨ 64 ≤ z') (hp : z % 2 = z' % 2)
    (hx : ∀ x ∈ xs, -6 ≤ x ∧ x ≤ 6) (hs : s+xs.length ≤ 6)
    (hv : -100+13*(xs.length:ℤ) ≤ v ∧ v ≤ 100-13*(xs.length:ℤ)) :
    movingHits width h z xs s used v = movingHits width h z' xs s used v := by
  induction xs generalizing s used v with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, sub_zero] at hs hv
    by_cases ho : s%2=1
    · simp [movingHits, ho, hit_far_shift width s v h z hw hs hv hh hz,
        hit_far_shift width s v h z' hw hs hv hh hz']
    · simp [movingHits, ho]
  | cons x xs ih =>
    have hx0 := hx x (by simp)
    have htail : ∀ t ∈ xs, -6 ≤ t ∧ t ≤ 6 := fun t ht => hx t (by simp [ht])
    have he : direction (x+z) = direction (x+z') := by
      unfold direction
      rw [Int.add_emod x z, Int.add_emod x z', hp]
    have hx₁ : -13 ≤ phaseAt s*(2*x+1) ∧ phaseAt s*(2*x+1) ≤ 13 := by
      unfold phaseAt
      split <;> simp <;> omega
    have hx₂ : -2 ≤ 2*phaseAt s*direction (x+z') ∧ 2*phaseAt s*direction (x+z') ≤ 2 := by
      unfold phaseAt direction
      split <;> split <;> decide
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hs hv
    rw [movingHits, movingHits, he,
      ih (s+1) (used+1) _ htail (by omega) (by omega),
      ih s (used+2) _ htail (by omega) (by omega)]

theorem supportHits_far_agree (b : Fin 3) (h z z' : ℤ) (xs : List ℤ)
    (hh : -4 ≤ h ∧ h ≤ 4) (hz : z ≤ -64 ∨ 64 ≤ z) (hz' : z' ≤ -64 ∨ 64 ≤ z')
    (hp : z % 2 = z' % 2) (hx : ∀ x ∈ xs, -6 ≤ x ∧ x ≤ 6) (hl : xs.length ≤ 6) :
    supportHits b h (xs.map (·+z)) = supportHits b h (xs.map (·+z')) := by
  rw [supportHits_translate, supportHits_translate]
  have hb := b.isLt
  exact movingHits_far_agree _ _ _ _ _ _ _ _ (by omega) hh hz hz' hp hx (by omega) (by omega)

end WangEight.Odd
